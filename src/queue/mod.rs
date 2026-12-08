//! Implementation of the queue logic.

pub mod buffered;

use crate::item::{Item, ItemHeader, ItemHeaderIter};

use self::{cache::CacheImpl, item::ItemUnborrowed};

use super::{
    Debug, Deref, DerefMut, Error, GenericStorage, MAX_WORD_SIZE, NorFlash, NorFlashExt, PageState,
    PhantomData, Range, cache, calculate_page_index, calculate_page_size, item,
    run_with_auto_repair,
};
use embedded_storage_async::nor_flash::MultiwriteNorFlash;

/// Configuration for a queue
pub struct QueueConfig<S> {
    flash_range: Range<u32>,
    _phantom: PhantomData<S>,
}

impl<S: NorFlash> QueueConfig<S> {
    /// Create a new queue configuration. Will panic if the data is invalid.
    /// If you want a fallible version, use [`Self::try_new`].
    #[must_use]
    pub const fn new(flash_range: Range<u32>) -> Self {
        match Self::try_new(flash_range) {
            Ok(config) => config,
            Err(_) => panic!("Queue config must be correct"),
        }
    }

    /// Create a new queue configuration. Will return None if the data is invalid
    pub const fn try_new(flash_range: Range<u32>) -> Result<Self, QueueConfigError> {
        if !flash_range.start.is_multiple_of(S::ERASE_SIZE as u32) {
            return Err(QueueConfigError::StartRangeNotAtPageBoundary);
        }
        if !flash_range.end.is_multiple_of(S::ERASE_SIZE as u32) {
            return Err(QueueConfigError::EndRangeNotAtPageBoundary);
        }
        // At least 1 page is used
        if flash_range.end - flash_range.start < (S::ERASE_SIZE as u32) {
            return Err(QueueConfigError::RangeTooSmall);
        }

        // A page must be able to store the 2 page states and at least one item header and a word for item data
        if S::ERASE_SIZE < S::WORD_SIZE * 3 + ItemHeader::data_address::<S>(0) as usize {
            return Err(QueueConfigError::PagesTooSmall);
        }
        if S::WORD_SIZE > MAX_WORD_SIZE {
            return Err(QueueConfigError::WordSizeTooLarge);
        }

        Ok(Self {
            flash_range,
            _phantom: PhantomData,
        })
    }
}

/// Error for [`QueueConfig`] constructor
#[derive(Debug, Clone, PartialEq, Eq)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum QueueConfigError {
    /// The start range address is not a multiple of the erase size
    StartRangeNotAtPageBoundary,
    /// The end range address is not a multiple of the erase size
    EndRangeNotAtPageBoundary,
    /// The queue needs at least 1 page to operate, but got less
    RangeTooSmall,
    /// The pages of the flash are too small to work with
    PagesTooSmall,
    /// The word size of the flash is bigger than [`MAX_WORD_SIZE`]
    WordSizeTooLarge,
}

/// A fifo queue storage
///
/// Use [`Self::push`] to add data to the fifo and use [`Self::peek`] and [`Self::pop`] to get the data back.
///
/// ## Basic API
///
/// ```rust
/// # use sequential_storage::cache::Cache;
/// # use sequential_storage::queue::{QueueConfig, QueueStorage};
/// # use mock_flash::MockFlashBase;
/// # use futures::executor::block_on;
/// # type Flash = MockFlashBase<10, 1, 4096>;
/// # mod mock_flash {
/// #   include!("../mock_flash.rs");
/// # }
/// #
/// # fn init_flash() -> Flash {
/// #     Flash::new(mock_flash::WriteCountCheck::Twice, None, false)
/// # }
/// #
/// # block_on(async {
///
/// // Initialize the flash. This can be internal or external
/// let mut flash = init_flash();
///
/// let mut storage = QueueStorage::new(flash, const { QueueConfig::new(0x1000..0x3000) }, Cache::new_uncached());
/// // We need to give the crate a buffer to work with.
/// // It must be big enough to serialize the biggest value of your storage type in.
/// let mut data_buffer = [0; 128];
///
/// let my_data = [10, 47, 29];
///
/// // We can push some data to the queue
/// storage.push(&my_data, false).await.unwrap();
///
/// // We can peek at the oldest data
///
/// assert_eq!(
///     &storage.peek(&mut data_buffer).await.unwrap().unwrap()[..],
///     &my_data[..]
/// );
///
/// // With popping we get back the oldest data, but that data is now also removed
///
/// assert_eq!(
///     &storage.pop(&mut data_buffer).await.unwrap().unwrap()[..],
///     &my_data[..]
/// );
///
/// // If we pop again, we find there's no data anymore
///
/// assert_eq!(
///     storage.pop(&mut data_buffer).await,
///     Ok(None)
/// );
/// # });
/// ```
#[cfg_attr(
    not(any(target_has_atomic = "32", feature = "portable-atomic")),
    allow(dead_code)
)]
pub struct QueueStorage<S: NorFlash, C: CacheImpl<()>> {
    inner: GenericStorage<S, C, ()>,
    pages_invalidated: u32,
    id: u32,
}

impl<S: NorFlash, C: CacheImpl<()>> QueueStorage<S, C> {
    /// Create a new (fifo) queue instance
    ///
    /// The provided cache instance must be new or must be in the exact correct state for the current flash contents.
    /// If the cache is bad, undesirable things will happen.
    /// So, it's ok to reuse the cache gotten from the [`Self::destroy`] method when the flash hasn't changed since calling destroy.
    pub const fn new(storage: S, config: QueueConfig<S>, cache: C) -> Self {
        Self {
            inner: GenericStorage {
                flash: storage,
                flash_range: config.flash_range,
                cache,
                _phantom: PhantomData,
            },
            pages_invalidated: 0,
            id: 0,
        }
    }

    /// Push data into the queue.
    /// The data can only be taken out with the [`Self::pop`] function.
    ///
    /// Old data will not be overwritten unless `allow_overwrite_old_data` is true.
    /// If it is, then if the queue is full, the oldest data is removed to make space for the new data.
    ///
    /// *Note: If a page is already used and you push more data than the remaining capacity of the page,
    /// the entire remaining capacity will go unused because the data is stored on the next page.*
    pub async fn push(
        &mut self,
        data: &[u8],
        allow_overwrite_old_data: bool,
    ) -> Result<(), Error<S::Error>> {
        run_with_auto_repair!(
            function = self.push_inner(data, allow_overwrite_old_data),
            repair = self.try_repair()
        )
    }

    async fn push_inner(
        &mut self,
        data: &[u8],
        allow_overwrite_old_data: bool,
    ) -> Result<(), Error<S::Error>> {
        if self.inner.cache.is_dirty() {
            self.inner.cache.invalidate_cache_state();
        }

        // Data must fit in a single page
        if data.len() > u16::MAX as usize
            || data.len()
                > calculate_page_size::<S>()
                    .saturating_sub(ItemHeader::data_address::<S>(0) as usize)
        {
            self.inner.cache.unmark_dirty();
            return Err(Error::ItemTooBig);
        }

        let current_page = self.find_youngest_page().await?;

        let page_data_start_address = self.inner.page_data_start_address(current_page);
        let page_data_end_address = self.inner.page_data_end_address(current_page);

        self.inner.partial_close_page(current_page).await?;

        // Find the last item on the page so we know where we need to write

        let mut next_address = self
            .inner
            .find_next_free_item_spot(
                page_data_start_address,
                page_data_end_address,
                data.len() as u32,
            )
            .await?;

        if next_address.is_none() {
            // No cap left on this page, move to the next page
            let next_page = self.inner.next_page(current_page);
            let next_page_state = self.inner.get_page_state_cached(next_page).await?;
            let single_page = next_page == current_page;

            match (next_page_state, single_page) {
                (PageState::Open, _) => {
                    self.inner.close_page(current_page).await?;
                    self.inner.partial_close_page(next_page).await?;
                    next_address = Some(self.inner.page_data_start_address(next_page));
                }
                (PageState::Closed, _) | (PageState::PartialOpen, true) => {
                    let next_page_data_start_address =
                        self.inner.page_data_start_address(next_page);

                    if !allow_overwrite_old_data
                        && self.inner.page_contains_live_data(next_page).await?
                    {
                        self.inner.cache.unmark_dirty();
                        return Err(Error::FullStorage);
                    }

                    self.open_oldest_page(next_page).await?;
                    if !single_page {
                        self.inner.close_page(current_page).await?;
                    }
                    self.inner.partial_close_page(next_page).await?;
                    next_address = Some(next_page_data_start_address);
                }
                (PageState::PartialOpen, false) => {
                    // This should never happen
                    return Err(Error::Corrupted {
                        #[cfg(feature = "_test")]
                        backtrace: std::backtrace::Backtrace::capture(),
                    });
                }
            }
        }

        Item::write_new(
            &mut self.inner.flash,
            self.inner.flash_range.clone(),
            &mut self.inner.cache,
            next_address.unwrap(),
            data,
        )
        .await?;

        self.inner.cache.unmark_dirty();
        Ok(())
    }

    /// Get an iterator-like interface to iterate over the items stored in the queue.
    /// This goes from oldest to newest.
    ///
    /// The iteration happens non-destructively, or in other words it peeks at every item.
    /// The returned entry has a [`QueueIteratorEntry::pop`] function with which you can decide to pop the item
    /// after you've seen the contents.
    pub async fn iter(&mut self) -> Result<QueueIterator<'_, S, C>, Error<S::Error>> {
        // Note: Corruption repair is done in these functions already
        QueueIterator::new(self).await
    }

    /// Get a bookmark at the end of the queue.
    ///
    /// Iterating from it with [`QueueBookmark::iter`] only gives the items that are pushed after this call.
    ///
    /// On targets without atomic CAS this is only available with the `portable-atomic` feature.
    #[cfg(any(target_has_atomic = "32", feature = "portable-atomic"))]
    pub async fn tail(&mut self) -> Result<QueueBookmark<S, C>, Error<S::Error>> {
        run_with_auto_repair!(function = self.tail_inner(), repair = self.try_repair())
    }

    #[cfg(any(target_has_atomic = "32", feature = "portable-atomic"))]
    async fn tail_inner(&mut self) -> Result<QueueBookmark<S, C>, Error<S::Error>> {
        if self.inner.cache.is_dirty() {
            self.inner.cache.invalidate_cache_state();
        }

        let youngest_page = self.find_youngest_page().await?;
        let oldest_page = self
            .inner
            .find_first_page(youngest_page, PageState::Closed)
            .await?
            .unwrap_or(youngest_page);

        let page_data_start_address = self.inner.page_data_start_address(youngest_page);
        let page_data_end_address = self.inner.page_data_end_address(youngest_page);

        let next_item_address = match self.inner.cache.first_item_after_written(youngest_page) {
            Some(next_item_address) => next_item_address,
            None => {
                ItemHeaderIter::new(
                    self.inner
                        .cache
                        .first_item_after_erased(youngest_page)
                        .unwrap_or(page_data_start_address),
                    page_data_end_address,
                )
                .traverse(&mut self.inner.flash, |_, _| true)
                .await?
                .1
            }
        };

        self.inner.cache.unmark_dirty();
        Ok(QueueBookmark {
            next_address: NextAddress::Address(next_item_address),
            previous_item_states: PreviousItemStates::Unpopped,
            oldest_page,
            pages_invalidated: self.pages_invalidated,
            storage_id: self.id(),
            _phantom: PhantomData,
        })
    }

    #[cfg(any(target_has_atomic = "32", feature = "portable-atomic"))]
    fn id(&mut self) -> u32 {
        #[cfg(target_has_atomic = "32")]
        use core::sync::atomic::{AtomicU32, Ordering};
        #[cfg(not(target_has_atomic = "32"))]
        use portable_atomic::{AtomicU32, Ordering};

        static NEXT_ID: AtomicU32 = AtomicU32::new(1);

        if self.id == 0 {
            self.id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        }

        self.id
    }

    /// Peek at the oldest data.
    ///
    /// If you also want to remove the data use [`Self::pop`].
    ///
    /// The data is written to the given `data_buffer` and the part that was written is returned.
    /// It is valid to only use the length of the returned slice and use the original `data_buffer`.
    /// The `data_buffer` may contain extra data on ranges after the returned slice.
    /// You should not depend on that data.
    ///
    /// If the data buffer is not big enough an error is returned.
    pub async fn peek<'d>(
        &mut self,
        data_buffer: &'d mut [u8],
    ) -> Result<Option<&'d mut [u8]>, Error<S::Error>> {
        // Note: Corruption repair is done in these functions already
        let mut iterator = self.iter().await?;

        let next_value = iterator.next(data_buffer).await?;

        match next_value {
            Some(entry) => Ok(Some(entry.into_buf())),
            None => Ok(None),
        }
    }

    /// Pop the oldest data from the queue.
    ///
    /// If you don't want to remove the data use [`Self::peek`].
    ///
    /// The data is written to the given `data_buffer` and the part that was written is returned.
    /// It is valid to only use the length of the returned slice and use the original `data_buffer`.
    /// The `data_buffer` may contain extra data on ranges after the returned slice.
    /// You should not depend on that data.
    ///
    /// If the data buffer is not big enough an error is returned.
    pub async fn pop<'d>(
        &mut self,
        data_buffer: &'d mut [u8],
    ) -> Result<Option<&'d mut [u8]>, Error<S::Error>>
    where
        S: MultiwriteNorFlash,
    {
        let mut iterator = self.iter().await?;

        let next_value = iterator.next(data_buffer).await?;

        match next_value {
            Some(entry) => Ok(Some(entry.pop().await?)),
            None => Ok(None),
        }
    }

    /// Find the largest size of data that can be stored.
    ///
    /// This will read through the entire flash to find the largest chunk of
    /// data that can be stored, taking alignment requirements of the item into account.
    ///
    /// If there is no space left, `None` is returned.
    pub async fn find_max_fit(&mut self) -> Result<Option<u32>, Error<S::Error>> {
        run_with_auto_repair!(
            function = self.find_max_fit_inner(),
            repair = self.try_repair()
        )
    }

    async fn find_max_fit_inner(&mut self) -> Result<Option<u32>, Error<S::Error>> {
        if self.inner.cache.is_dirty() {
            self.inner.cache.invalidate_cache_state();
        }

        let current_page = self.find_youngest_page().await?;

        // Check if we have space on the next page
        let next_page = self.inner.next_page(current_page);
        match self.inner.get_page_state_cached(next_page).await? {
            state @ PageState::Closed => {
                if self.inner.is_page_empty(next_page, Some(state)).await? {
                    self.inner.cache.unmark_dirty();
                    return Ok(Some((calculate_page_size::<S>()) as u32));
                }
            }
            PageState::Open => {
                self.inner.cache.unmark_dirty();
                return Ok(Some((calculate_page_size::<S>()) as u32));
            }
            PageState::PartialOpen => {
                // This should never happen
                return Err(Error::Corrupted {
                    #[cfg(feature = "_test")]
                    backtrace: std::backtrace::Backtrace::capture(),
                });
            }
        }

        // See how much space we can find in the current page.
        let page_data_start_address = self.inner.page_data_start_address(current_page);
        let page_data_end_address = self.inner.page_data_end_address(current_page);

        let next_item_address = match self.inner.cache.first_item_after_written(current_page) {
            Some(next_item_address) => next_item_address,
            None => {
                ItemHeaderIter::new(
                    self.inner
                        .cache
                        .first_item_after_erased(current_page)
                        .unwrap_or(page_data_start_address),
                    page_data_end_address,
                )
                .traverse(&mut self.inner.flash, |_, _| true)
                .await?
                .1
            }
        };

        self.inner.cache.unmark_dirty();
        Ok(ItemHeader::available_data_bytes::<S>(
            page_data_end_address - next_item_address,
        ))
    }

    /// Calculate how much space is left free in the queue (in bytes).
    ///
    /// The number given back is accurate, however there are lots of things that add overhead and padding.
    /// Every push is an item with its own overhead. You can check the overhead per item with [`Self::item_overhead_size`].
    ///
    /// Furthermore, every item has to fully fit in a page. So if a page has 50 bytes left and you push an item of 60 bytes,
    /// the current page is closed and the item is stored on the next page, 'wasting' the 50 you had.
    ///
    /// So unless you're tracking all this, the returned number should only be used as a rough indication.
    pub async fn space_left(&mut self) -> Result<u32, Error<S::Error>> {
        run_with_auto_repair!(
            function = self.space_left_inner(),
            repair = self.try_repair()
        )
    }

    async fn space_left_inner(&mut self) -> Result<u32, Error<S::Error>> {
        if self.inner.cache.is_dirty() {
            self.inner.cache.invalidate_cache_state();
        }

        let mut total_free_space = 0;

        for page in self.inner.get_pages(0) {
            let state = self.inner.get_page_state_cached(page).await?;
            let page_empty = self.inner.is_page_empty(page, Some(state)).await?;

            if state.is_closed() && !page_empty {
                continue;
            }

            // See how much space we can find in the current page.
            let page_data_start_address = self.inner.page_data_start_address(page);
            let page_data_end_address = self.inner.page_data_end_address(page);

            if page_empty {
                total_free_space += page_data_end_address - page_data_start_address;
                continue;
            }

            // Partial open page
            let next_item_address = match self.inner.cache.first_item_after_written(page) {
                Some(next_item_address) => next_item_address,
                None => {
                    ItemHeaderIter::new(
                        self.inner
                            .cache
                            .first_item_after_erased(page)
                            .unwrap_or(page_data_start_address),
                        page_data_end_address,
                    )
                    .traverse(&mut self.inner.flash, |_, _| true)
                    .await?
                    .1
                }
            };

            if ItemHeader::available_data_bytes::<S>(page_data_end_address - next_item_address)
                .is_none()
            {
                // No data fits on this partial open page anymore.
                // So if all data on this is already erased, then this page might as well be counted as empty.
                // We can use [is_page_empty] and lie to to it so it checks the items.
                if self
                    .inner
                    .is_page_empty(page, Some(PageState::Closed))
                    .await?
                {
                    total_free_space += page_data_end_address - page_data_start_address;
                    continue;
                }
            }

            total_free_space += page_data_end_address - next_item_address;
        }

        self.inner.cache.unmark_dirty();
        Ok(total_free_space)
    }

    async fn find_youngest_page(&mut self) -> Result<usize, Error<S::Error>> {
        let last_used_page = self
            .inner
            .find_first_page(0, PageState::PartialOpen)
            .await?;

        if let Some(last_used_page) = last_used_page {
            return Ok(last_used_page);
        }

        // We have no partial open page. Search for a closed page to anker ourselves to
        let first_closed_page = self.inner.find_first_page(0, PageState::Closed).await?;

        let first_open_page = match first_closed_page {
            Some(anchor) => {
                // We have at least one closed page
                // The first one after is the page we need to use
                self.inner.find_first_page(anchor, PageState::Open).await?
            }
            None => {
                // No closed pages and no partial open pages, so all pages should be open
                // Might as well start at page 0
                Some(0)
            }
        };

        if let Some(first_open_page) = first_open_page {
            return Ok(first_open_page);
        }

        // All pages are closed... This is not correct.
        Err(Error::Corrupted {
            #[cfg(feature = "_test")]
            backtrace: std::backtrace::Backtrace::capture(),
        })
    }

    async fn find_oldest_page(&mut self) -> Result<usize, Error<S::Error>> {
        let youngest_page = self.find_youngest_page().await?;

        // The oldest page is the first non-open page after the youngest page
        let oldest_closed_page = self
            .inner
            .find_first_page(youngest_page, PageState::Closed)
            .await?;

        Ok(oldest_closed_page.unwrap_or(youngest_page))
    }

    /// Try to repair the state of the flash to hopefully get back everything in working order.
    /// Care is taken that no data is lost, but this depends on correctly repairing the state and
    /// so is only best effort.
    ///
    /// This function might be called after a different function returned the [`Error::Corrupted`] error.
    /// There's no guarantee it will work.
    ///
    /// If this function or the function call after this crate returns [`Error::Corrupted`], then it's unlikely
    /// that the state can be recovered. To at least make everything function again at the cost of losing the data,
    /// erase the flash range.
    async fn try_repair(&mut self) -> Result<(), Error<S::Error>> {
        self.inner.cache.invalidate_cache_state();
        self.pages_invalidated = self
            .pages_invalidated
            .wrapping_add(self.inner.page_count().get() as u32);

        self.inner.try_general_repair().await?;
        Ok(())
    }

    async fn open_oldest_page(&mut self, page_index: usize) -> Result<(), Error<S::Error>> {
        let page_count = self.inner.page_count().get() as u32;

        // Bookmarks assume that every count is a page that has really been erased.
        // If the erase fails or is cancelled we don't know if it has, so everything stays invalidated until it has succeeded.
        self.pages_invalidated = self.pages_invalidated.wrapping_add(page_count);
        self.inner.open_page(page_index).await?;
        self.pages_invalidated = self.pages_invalidated.wrapping_sub(page_count - 1);

        Ok(())
    }

    async fn find_start_address(&mut self) -> Result<NextAddress, Error<S::Error>> {
        if self.inner.cache.is_dirty() {
            self.inner.cache.invalidate_cache_state();
        }

        let oldest_page = self.find_oldest_page().await?;

        // We start at the start of the oldest page
        let current_address = match self.inner.cache.first_item_after_erased(oldest_page) {
            Some(address) => address,
            None => self.inner.page_data_start_address(oldest_page),
        };

        Ok(NextAddress::Address(current_address))
    }

    /// Resets the flash in the entire given flash range.
    ///
    /// This is just a thin helper function as it just calls the flash's erase function.
    pub fn erase_all(&mut self) -> impl Future<Output = Result<(), Error<S::Error>>> {
        self.pages_invalidated = self
            .pages_invalidated
            .wrapping_add(self.inner.page_count().get() as u32);
        self.inner.erase_all()
    }

    /// Get the minimal overhead size per stored item for the given flash type.
    ///
    /// The associated data of each item is additionally padded to a full flash word size, but that's not part of this number.\
    /// This means the full item length is `returned number + (data length).next_multiple_of(S::WORD_SIZE)`.
    #[must_use]
    pub const fn item_overhead_size() -> u32 {
        GenericStorage::<S, C, ()>::item_overhead_size()
    }

    /// Destroy the instance to get back the flash and the cache.
    ///
    /// The cache can be passed to a new storage instance, but only for the same flash region and if nothing has changed in flash.
    pub fn destroy(self) -> (S, C) {
        self.inner.destroy()
    }

    /// Get a reference to the flash. Mutating the memory is at your own risk.
    pub const fn flash(&mut self) -> &mut S {
        self.inner.flash()
    }

    /// Get the flash range being used
    pub const fn flash_range(&self) -> Range<u32> {
        self.inner.flash_range()
    }

    /// Get a reference to the cache
    #[cfg(any(test, fuzzing))]
    pub const fn cache(&mut self) -> &mut C {
        &mut self.inner.cache
    }

    #[cfg(any(test, feature = "std", fuzzing))]
    /// Print all items in flash to the returned string
    ///
    /// This is meant as a debugging utility. The string format is not stable.
    pub fn print_items(&mut self) -> impl Future<Output = String> {
        self.inner.print_items()
    }
}

#[derive(PartialEq, Eq, Clone, Copy, Debug)]
enum PreviousItemStates {
    AllPopped,
    AllButCurrentPopped,
    Unpopped,
}

/// An iterator-like interface for peeking into data stored in flash with the option to pop it.
#[cfg_attr(
    not(any(target_has_atomic = "32", feature = "portable-atomic")),
    allow(dead_code)
)]
pub struct QueueIterator<'s, S: NorFlash, C: CacheImpl<()>> {
    storage: &'s mut QueueStorage<S, C>,
    next_address: NextAddress,
    previous_item_states: PreviousItemStates,
    oldest_page: usize,
    stopped_at_address: Option<u32>,
}

impl<S: NorFlash, C: CacheImpl<()>> Debug for QueueIterator<'_, S, C> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("QueueIterator")
            .field("current_address", &self.next_address)
            .finish_non_exhaustive()
    }
}

#[derive(Debug, Clone, Copy)]
enum NextAddress {
    Address(u32),
    PageAfter(usize),
}

impl<'s, S: NorFlash, C: CacheImpl<()>> QueueIterator<'s, S, C> {
    async fn new(storage: &'s mut QueueStorage<S, C>) -> Result<Self, Error<S::Error>> {
        let start_address = run_with_auto_repair!(
            function = storage.find_start_address(),
            repair = storage.try_repair()
        )?;

        let oldest_page = match start_address {
            NextAddress::Address(address) => {
                calculate_page_index::<S>(storage.inner.flash_range.clone(), address)
            }
            NextAddress::PageAfter(index) => storage.inner.next_page(index),
        };

        Ok(Self {
            storage,
            next_address: start_address,
            previous_item_states: PreviousItemStates::AllPopped,
            oldest_page,
            stopped_at_address: None,
        })
    }

    /// Create a [QueueBookmark] at the iterator's current position, allowing you to start iterating here
    /// later with [QueueBookmark::iter].
    #[cfg(any(target_has_atomic = "32", feature = "portable-atomic"))]
    #[must_use]
    pub fn bookmark(&mut self) -> QueueBookmark<S, C> {
        let next_address = match (self.next_address, self.stopped_at_address) {
            (NextAddress::PageAfter(page), Some(address))
                if page
                    == calculate_page_index::<S>(
                        self.storage.inner.flash_range.clone(),
                        address,
                    ) =>
            {
                NextAddress::Address(address)
            }
            (next_address, _) => next_address,
        };

        QueueBookmark {
            next_address,
            previous_item_states: self.previous_item_states,
            oldest_page: self.oldest_page,
            pages_invalidated: self.storage.pages_invalidated,
            storage_id: self.storage.id(),
            _phantom: PhantomData,
        }
    }

    /// Get the next entry.
    ///
    /// If there are no more entries, None is returned.
    ///
    /// The `data_buffer` has to be large enough to be able to hold the largest item in flash.
    pub async fn next<'d, 'q>(
        &'q mut self,
        data_buffer: &'d mut [u8],
    ) -> Result<Option<QueueIteratorEntry<'s, 'd, 'q, S, C>>, Error<S::Error>> {
        // We continue from a place where the current item wasn't popped
        // That means that from now on, the next item will have unpopped items behind it
        if self.previous_item_states == PreviousItemStates::AllButCurrentPopped {
            self.previous_item_states = PreviousItemStates::Unpopped;
        }

        let value = run_with_auto_repair!(
            function = self.next_inner(data_buffer),
            repair = self.storage.try_repair()
        );

        match value {
            Ok(Some((item, address))) => Ok(Some(QueueIteratorEntry {
                iter: self,
                item: item.reborrow(data_buffer).ok_or_else(|| Error::LogicBug {
                    #[cfg(feature = "_test")]
                    backtrace: std::backtrace::Backtrace::capture(),
                })?,
                address,
            })),
            Ok(None) => Ok(None),
            Err(e) => Err(e),
        }
    }

    async fn next_inner(
        &mut self,
        data_buffer: &mut [u8],
    ) -> Result<Option<(ItemUnborrowed, u32)>, Error<S::Error>> {
        if self.storage.inner.cache.is_dirty() {
            self.storage.inner.cache.invalidate_cache_state();
        }

        loop {
            // Get the current page and address based on what was stored
            let (current_page, current_address) = match self.next_address {
                NextAddress::PageAfter(previous_page) => {
                    let next_page = self.storage.inner.next_page(previous_page);
                    if self
                        .storage
                        .inner
                        .get_page_state_cached(next_page)
                        .await?
                        .is_open()
                        || next_page == self.oldest_page
                    {
                        self.storage.inner.cache.unmark_dirty();
                        return Ok(None);
                    }

                    // We now know the previous page was left because there were no items on there anymore
                    // If we know all those items were popped, we can proactively open the previous page
                    // This is amazing for performance
                    if self.previous_item_states == PreviousItemStates::AllPopped {
                        self.storage.open_oldest_page(previous_page).await?;
                        self.oldest_page = next_page;
                    }

                    let current_address = self.storage.inner.page_data_start_address(next_page);

                    self.next_address = NextAddress::Address(current_address);

                    (next_page, current_address)
                }
                NextAddress::Address(address) => (
                    calculate_page_index::<S>(self.storage.inner.flash_range.clone(), address),
                    address,
                ),
            };

            let page_data_end_address = self.storage.inner.page_data_end_address(current_page);

            // Search for the first item with data
            let mut it = ItemHeaderIter::new(current_address, page_data_end_address);
            // No need to worry about cache here since that has been dealt with at the creation of this iterator
            let (found_item_header, found_item_address) = it
                .traverse(&mut self.storage.inner.flash, |header, _| {
                    header.crc.is_none()
                })
                .await?;
            if let Some(found_item_header) = found_item_header {
                let maybe_item = found_item_header
                    .read_item(
                        &mut self.storage.inner.flash,
                        data_buffer,
                        found_item_address,
                        page_data_end_address,
                    )
                    .await?;

                match maybe_item {
                    item::MaybeItem::Corrupted(header, _) => {
                        let next_address = header.next_item_address::<S>(found_item_address);
                        self.next_address = if next_address >= page_data_end_address {
                            NextAddress::PageAfter(current_page)
                        } else {
                            NextAddress::Address(next_address)
                        };
                    }
                    item::MaybeItem::Erased(_, _) => {
                        // Item is already erased
                        return Err(Error::LogicBug {
                            #[cfg(feature = "_test")]
                            backtrace: std::backtrace::Backtrace::capture(),
                        });
                    }
                    item::MaybeItem::Present(item) => {
                        let next_address = item.header.next_item_address::<S>(found_item_address);
                        self.next_address = if next_address >= page_data_end_address {
                            NextAddress::PageAfter(current_page)
                        } else {
                            NextAddress::Address(next_address)
                        };

                        // Record that the current item hasn't been popped (yet)
                        if self.previous_item_states == PreviousItemStates::AllPopped {
                            self.previous_item_states = PreviousItemStates::AllButCurrentPopped;
                        }

                        // Return the item we found
                        self.storage.inner.cache.unmark_dirty();
                        return Ok(Some((item.unborrow(), found_item_address)));
                    }
                }
            } else {
                self.stopped_at_address = Some(found_item_address);
                self.next_address = NextAddress::PageAfter(current_page);
            }
        }
    }
}

/// A position in the queue, made with [`QueueIterator::bookmark`] or [`QueueStorage::tail`].
///
/// If the page that the bookmark points to is erased, the bookmark becomes invalid and all functions
/// will return the error [`BookmarkError::Invalid`],
///
/// Bookmarks are specific to each [`QueueStorage`] instance. Passing in the wrong `storage` argument will return
/// the error [`BookmarkError::WrongStorage`].
#[cfg(any(target_has_atomic = "32", feature = "portable-atomic"))]
pub struct QueueBookmark<S: NorFlash, C: CacheImpl<()>> {
    next_address: NextAddress,
    previous_item_states: PreviousItemStates,
    oldest_page: usize,
    pages_invalidated: u32,
    storage_id: u32,
    _phantom: PhantomData<fn() -> (S, C)>,
}

#[cfg(any(target_has_atomic = "32", feature = "portable-atomic"))]
impl<S: NorFlash, C: CacheImpl<()>> Clone for QueueBookmark<S, C> {
    fn clone(&self) -> Self {
        Self {
            next_address: self.next_address,
            previous_item_states: self.previous_item_states,
            oldest_page: self.oldest_page,
            pages_invalidated: self.pages_invalidated,
            storage_id: self.storage_id,
            _phantom: PhantomData,
        }
    }
}

#[cfg(any(target_has_atomic = "32", feature = "portable-atomic"))]
impl<S: NorFlash, C: CacheImpl<()>> Debug for QueueBookmark<S, C> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("QueueBookmark")
            .field("next_address", &self.next_address)
            .finish_non_exhaustive()
    }
}

#[cfg(any(target_has_atomic = "32", feature = "portable-atomic"))]
impl<S: NorFlash, C: CacheImpl<()>> QueueBookmark<S, C> {
    /// Start iterating from the bookmark's position.
    ///
    /// Returns the errors
    /// - [`BookmarkError::Invalid`] when the bookmark itself is invalid
    pub fn iter<'s>(
        &self,
        storage: &'s mut QueueStorage<S, C>,
    ) -> Result<QueueIterator<'s, S, C>, BookmarkError> {
        let (_, oldest_page) = self.current_and_oldest_page(storage)?;

        Ok(QueueIterator {
            storage,
            next_address: self.next_address,
            previous_item_states: self.previous_item_states,
            oldest_page,
            stopped_at_address: None,
        })
    }

    /// Get a bookmark pointing to the last page start that comes before this bookmark.
    ///
    /// For a bookmark that is somewhere on a page, this is the start of that same page.
    /// For a bookmark that is at the start of a page, this is the start of the page before it.
    /// [None] if this bookmark is at the start of the oldest page.
    ///
    /// Returns the errors
    /// - [`BookmarkError::Invalid`] when the bookmark itself is invalid
    pub fn previous_page_start(
        &self,
        storage: &QueueStorage<S, C>,
    ) -> Result<Option<Self>, BookmarkError> {
        let (current_page, oldest_page) = self.current_and_oldest_page(storage)?;

        let current_page_start = storage.inner.page_data_start_address(current_page);
        let is_at_page_start = matches!(
            self.next_address,
            NextAddress::Address(address) if address == current_page_start
        );

        let page = if !is_at_page_start {
            current_page
        } else if current_page != oldest_page {
            storage.inner.previous_page(current_page)
        } else {
            return Ok(None);
        };

        Ok(Some(Self {
            next_address: NextAddress::Address(storage.inner.page_data_start_address(page)),
            previous_item_states: PreviousItemStates::Unpopped,
            oldest_page,
            pages_invalidated: storage.pages_invalidated,
            storage_id: self.storage_id,
            _phantom: PhantomData,
        }))
    }

    fn current_and_oldest_page(
        &self,
        storage: &QueueStorage<S, C>,
    ) -> Result<(usize, usize), BookmarkError> {
        if storage.id != self.storage_id {
            return Err(BookmarkError::WrongStorage);
        }

        let page_count = storage.inner.page_count().get();
        let current_page = match self.next_address {
            NextAddress::Address(address) => {
                calculate_page_index::<S>(storage.inner.flash_range.clone(), address)
            }
            NextAddress::PageAfter(page) => page,
        };

        let pages_ahead_of_oldest = (current_page + page_count - self.oldest_page) % page_count;
        let pages_invalidated_since = storage
            .pages_invalidated
            .wrapping_sub(self.pages_invalidated) as usize;

        if pages_invalidated_since > pages_ahead_of_oldest {
            return Err(BookmarkError::Invalid);
        }

        Ok((
            current_page,
            (self.oldest_page + pages_invalidated_since) % page_count,
        ))
    }
}

/// Error for [`QueueBookmark::iter`] and [`QueueBookmark::previous_page_start`]
#[cfg(any(target_has_atomic = "32", feature = "portable-atomic"))]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum BookmarkError {
    /// This bookmark is no longer valid as it points to data that has been erased.
    Invalid,
    /// The storage provided is not the same instance that the bookmark was created on.
    WrongStorage,
}

/// An entry in the iteration over the queue flash
pub struct QueueIteratorEntry<'s, 'd, 'q, S: NorFlash, CI: CacheImpl<()>> {
    iter: &'q mut QueueIterator<'s, S, CI>,
    address: u32,
    item: Item<'d>,
}

impl<S: NorFlash, CI: CacheImpl<()>> Deref for QueueIteratorEntry<'_, '_, '_, S, CI> {
    type Target = [u8];

    fn deref(&self) -> &Self::Target {
        self.item.data()
    }
}

impl<S: NorFlash, CI: CacheImpl<()>> DerefMut for QueueIteratorEntry<'_, '_, '_, S, CI> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.item.data_mut()
    }
}

impl<'d, S: NorFlash, CI: CacheImpl<()>> QueueIteratorEntry<'_, 'd, '_, S, CI> {
    /// Get a mutable reference to the data of this entry, but consume the entry too.
    /// This function has some relaxed lifetime constraints compared to the deref impls.
    #[must_use]
    pub fn into_buf(self) -> &'d mut [u8] {
        self.item.data_owned()
    }

    /// Pop the data in flash that corresponds to this entry. This makes it so
    /// future peeks won't find this data anymore.
    pub async fn pop(self) -> Result<&'d mut [u8], Error<S::Error>>
    where
        S: MultiwriteNorFlash,
    {
        let (header, item_data_buffer) = self.item.header_and_data_owned();

        // We're popping ourself, so if all previous but us were popped, then now all are popped again
        if self.iter.previous_item_states == PreviousItemStates::AllButCurrentPopped {
            self.iter.previous_item_states = PreviousItemStates::AllPopped;
        }

        header
            .erase_data(
                &mut self.iter.storage.inner.flash,
                self.iter.storage.inner.flash_range.clone(),
                &mut self.iter.storage.inner.cache,
                self.address,
            )
            .await?;

        self.iter.storage.inner.cache.unmark_dirty();
        Ok(item_data_buffer)
    }

    /// Get the flash address of the item
    #[cfg(feature = "_test")]
    pub fn address(&self) -> u32 {
        self.address
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        AlignedBuf,
        cache::Cache,
        mock_flash::{self, FlashAverageStatsResult, FlashStatsResult, WriteCountCheck},
    };

    use super::*;
    use futures_test::test;

    type MockFlashBig = mock_flash::MockFlashBase<4, 4, 256>;
    type MockFlashTiny = mock_flash::MockFlashBase<2, 1, 32>;

    #[test]
    async fn peek_and_overwrite_old_data() {
        let mut storage = QueueStorage::new(
            MockFlashTiny::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x00..0x40) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);
        const DATA_SIZE: usize = 22;

        assert_eq!(storage.space_left().await.unwrap(), 60);

        assert_eq!(storage.peek(&mut data_buffer).await.unwrap(), None);

        data_buffer[..DATA_SIZE].copy_from_slice(&[0xAA; DATA_SIZE]);
        storage
            .push(&data_buffer[..DATA_SIZE], false)
            .await
            .unwrap();

        assert_eq!(storage.space_left().await.unwrap(), 30);

        assert_eq!(
            storage.peek(&mut data_buffer).await.unwrap().unwrap(),
            &[0xAA; DATA_SIZE]
        );
        data_buffer[..DATA_SIZE].copy_from_slice(&[0xBB; DATA_SIZE]);
        storage
            .push(&data_buffer[..DATA_SIZE], false)
            .await
            .unwrap();

        assert_eq!(storage.space_left().await.unwrap(), 0);

        assert_eq!(
            storage.peek(&mut data_buffer).await.unwrap().unwrap(),
            &[0xAA; DATA_SIZE]
        );

        // Flash is full, this should fail
        data_buffer[..DATA_SIZE].copy_from_slice(&[0xCC; DATA_SIZE]);
        storage
            .push(&data_buffer[..DATA_SIZE], false)
            .await
            .unwrap_err();
        // Now we allow overwrite, so it should work
        data_buffer[..DATA_SIZE].copy_from_slice(&[0xDD; DATA_SIZE]);
        storage.push(&data_buffer[..DATA_SIZE], true).await.unwrap();

        assert_eq!(
            storage.peek(&mut data_buffer).await.unwrap().unwrap(),
            &[0xBB; DATA_SIZE]
        );
        assert_eq!(
            storage.pop(&mut data_buffer).await.unwrap().unwrap(),
            &[0xBB; DATA_SIZE]
        );

        assert_eq!(storage.space_left().await.unwrap(), 30);

        assert_eq!(
            storage.peek(&mut data_buffer).await.unwrap().unwrap(),
            &[0xDD; DATA_SIZE]
        );
        assert_eq!(
            storage.pop(&mut data_buffer).await.unwrap().unwrap(),
            &[0xDD; DATA_SIZE]
        );

        assert_eq!(storage.space_left().await.unwrap(), 60);

        assert_eq!(storage.peek(&mut data_buffer).await.unwrap(), None);
        assert_eq!(storage.pop(&mut data_buffer).await.unwrap(), None);
    }

    #[test]
    async fn push_pop() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );

        let mut data_buffer = AlignedBuf([0; 1024]);

        for i in 0..2000 {
            println!("{i}");
            let data = vec![i as u8; i % 512 + 1];

            storage.push(&data, true).await.unwrap();
            assert_eq!(
                storage.peek(&mut data_buffer).await.unwrap().unwrap(),
                &data,
                "At {i}"
            );
            assert_eq!(
                storage.pop(&mut data_buffer).await.unwrap().unwrap(),
                &data,
                "At {i}"
            );
            assert_eq!(
                storage.peek(&mut data_buffer).await.unwrap(),
                None,
                "At {i}"
            );
        }
    }

    #[test]
    async fn iter_pop_out_of_order() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );

        let mut data_buffer = AlignedBuf([0; 1024]);

        let gen_data = |i: usize| vec![i as u8; i % 512 + 1];
        const COUNT: usize = 20;

        for i in 0..COUNT {
            storage.push(&gen_data(i), false).await.unwrap();
        }

        let mut iterator = storage.iter().await.unwrap();
        let mut i = 0;
        while let Some(entry) = iterator.next(&mut data_buffer).await.unwrap() {
            if i % 2 == 1 {
                assert_eq!(entry.pop().await.unwrap(), gen_data(i));
            }

            i += 1;
        }
        assert_eq!(i, COUNT);

        let mut iterator = storage.iter().await.unwrap();
        let mut i = 0;
        while let Some(entry) = iterator.next(&mut data_buffer).await.unwrap() {
            assert_eq!(entry.into_buf(), gen_data(i));
            i += 2;
        }
        assert_eq!(i, COUNT);
    }

    #[test]
    async fn push_pop_tiny() {
        let mut storage = QueueStorage::new(
            MockFlashTiny::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x00..0x40) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        for i in 0..2000 {
            println!("{i}");
            let data = vec![i as u8; i % 20 + 1];

            println!("PUSH");
            storage.push(&data, true).await.unwrap();
            assert_eq!(
                storage.peek(&mut data_buffer).await.unwrap().unwrap(),
                &data,
                "At {i}"
            );
            println!("POP");
            assert_eq!(
                storage.pop(&mut data_buffer).await.unwrap().unwrap(),
                &data,
                "At {i}"
            );
            println!("PEEK");
            assert_eq!(
                storage.peek(&mut data_buffer).await.unwrap(),
                None,
                "At {i}"
            );
            println!("DONE");
        }
    }

    #[test]
    /// Same as [push_lots_then_pop_lots], except with added peeking and using the iterator style
    async fn push_peek_pop_many() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        let mut push_stats = FlashStatsResult::default();
        let mut pushes = 0;
        let mut peek_stats = FlashStatsResult::default();
        let mut peeks = 0;
        let mut pop_stats = FlashStatsResult::default();
        let mut pops = 0;

        for loop_index in 0..100 {
            println!("Loop index: {loop_index}");

            for i in 0..20 {
                let start_snapshot = storage.flash().stats_snapshot();
                let data = vec![i as u8; 50];
                storage.push(&data, false).await.unwrap();
                pushes += 1;
                push_stats += start_snapshot.compare_to(storage.flash().stats_snapshot());
            }

            let start_snapshot = storage.flash().stats_snapshot();
            let mut iterator = storage.iter().await.unwrap();
            peek_stats += start_snapshot.compare_to(iterator.storage.flash().stats_snapshot());
            for i in 0..5 {
                let start_snapshot = iterator.storage.flash().stats_snapshot();
                let data = [i as u8; 50];
                assert_eq!(
                    iterator
                        .next(&mut data_buffer)
                        .await
                        .unwrap()
                        .unwrap()
                        .deref(),
                    &data[..],
                    "At {i}"
                );
                peeks += 1;
                peek_stats += start_snapshot.compare_to(iterator.storage.flash().stats_snapshot());
            }

            let start_snapshot = storage.flash().stats_snapshot();
            let mut iterator = storage.iter().await.unwrap();
            pop_stats += start_snapshot.compare_to(iterator.storage.flash().stats_snapshot());
            for i in 0..5 {
                let start_snapshot = iterator.storage.flash().stats_snapshot();
                let data = vec![i as u8; 50];
                assert_eq!(
                    iterator
                        .next(&mut data_buffer)
                        .await
                        .unwrap()
                        .unwrap()
                        .pop()
                        .await
                        .unwrap(),
                    &data,
                    "At {i}"
                );
                pops += 1;
                pop_stats += start_snapshot.compare_to(iterator.storage.flash().stats_snapshot());
            }

            for i in 20..25 {
                let start_snapshot = storage.flash().stats_snapshot();
                let data = vec![i as u8; 50];
                storage.push(&data, false).await.unwrap();
                pushes += 1;
                push_stats += start_snapshot.compare_to(storage.flash().stats_snapshot());
            }

            let start_snapshot = storage.flash().stats_snapshot();
            let mut iterator = storage.iter().await.unwrap();
            peek_stats += start_snapshot.compare_to(iterator.storage.flash().stats_snapshot());
            for i in 5..25 {
                let start_snapshot = iterator.storage.flash().stats_snapshot();
                let data = vec![i as u8; 50];
                assert_eq!(
                    iterator
                        .next(&mut data_buffer)
                        .await
                        .unwrap()
                        .unwrap()
                        .deref(),
                    &data,
                    "At {i}"
                );
                peeks += 1;
                peek_stats += start_snapshot.compare_to(iterator.storage.flash().stats_snapshot());
            }

            let start_snapshot = storage.flash().stats_snapshot();
            let mut iterator = storage.iter().await.unwrap();
            pop_stats += start_snapshot.compare_to(iterator.storage.flash().stats_snapshot());
            for i in 5..25 {
                let start_snapshot = iterator.storage.flash().stats_snapshot();
                let data = vec![i as u8; 50];
                assert_eq!(
                    iterator
                        .next(&mut data_buffer)
                        .await
                        .unwrap()
                        .unwrap()
                        .pop()
                        .await
                        .unwrap(),
                    &data,
                    "At {i}"
                );
                pops += 1;
                pop_stats += start_snapshot.compare_to(iterator.storage.flash().stats_snapshot());
            }
        }

        // Assert the performance. These numbers can be changed if acceptable.
        approx::assert_relative_eq!(
            push_stats.take_average(pushes),
            FlashAverageStatsResult {
                avg_erases: 0.0,
                avg_reads: 16.864,
                avg_writes: 3.1252,
                avg_bytes_read: 105.4112,
                avg_bytes_written: 60.5008
            }
        );
        approx::assert_relative_eq!(
            peek_stats.take_average(peeks),
            FlashAverageStatsResult {
                avg_erases: 0.0052,
                avg_reads: 3.8656,
                avg_writes: 0.0,
                avg_bytes_read: 70.4256,
                avg_bytes_written: 0.0
            }
        );
        approx::assert_relative_eq!(
            pop_stats.take_average(pops),
            FlashAverageStatsResult {
                avg_erases: 0.0572,
                avg_reads: 3.7772,
                avg_writes: 1.0,
                avg_bytes_read: 69.7184,
                avg_bytes_written: 8.0
            }
        );
    }

    #[test]
    async fn push_lots_then_pop_lots() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        let mut push_stats = FlashStatsResult::default();
        let mut pushes = 0;
        let mut pop_stats = FlashStatsResult::default();
        let mut pops = 0;

        for loop_index in 0..100 {
            println!("Loop index: {loop_index}");

            for i in 0..20 {
                let start_snapshot = storage.flash().stats_snapshot();
                let data = vec![i as u8; 50];
                storage.push(&data, false).await.unwrap();
                pushes += 1;
                push_stats += start_snapshot.compare_to(storage.flash().stats_snapshot());
            }

            for i in 0..5 {
                let start_snapshot = storage.flash().stats_snapshot();
                let data = vec![i as u8; 50];
                assert_eq!(
                    storage.pop(&mut data_buffer).await.unwrap().unwrap(),
                    &data,
                    "At {i}"
                );
                pops += 1;
                pop_stats += start_snapshot.compare_to(storage.flash().stats_snapshot());
            }

            for i in 20..25 {
                let start_snapshot = storage.flash().stats_snapshot();
                let data = vec![i as u8; 50];
                storage.push(&data, false).await.unwrap();
                pushes += 1;
                push_stats += start_snapshot.compare_to(storage.flash().stats_snapshot());
            }

            for i in 5..25 {
                let start_snapshot = storage.flash().stats_snapshot();
                let data = vec![i as u8; 50];
                assert_eq!(
                    storage.pop(&mut data_buffer).await.unwrap().unwrap(),
                    &data,
                    "At {i}"
                );
                pops += 1;
                pop_stats += start_snapshot.compare_to(storage.flash().stats_snapshot());
            }
        }

        // Assert the performance. These numbers can be changed if acceptable.
        approx::assert_relative_eq!(
            push_stats.take_average(pushes),
            FlashAverageStatsResult {
                avg_erases: 0.0,
                avg_reads: 16.864,
                avg_writes: 3.1252,
                avg_bytes_read: 105.4112,
                avg_bytes_written: 60.5008
            }
        );
        approx::assert_relative_eq!(
            pop_stats.take_average(pops),
            FlashAverageStatsResult {
                avg_erases: 0.0624,
                avg_reads: 23.5768,
                avg_writes: 1.0,
                avg_bytes_read: 180.512,
                avg_bytes_written: 8.0
            }
        );
    }

    #[test]
    async fn pop_with_empty_section() {
        let mut storage = QueueStorage::new(
            MockFlashTiny::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x00..0x40) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        data_buffer[..20].copy_from_slice(&[0xAA; 20]);
        storage.push(&data_buffer[0..20], false).await.unwrap();
        data_buffer[..20].copy_from_slice(&[0xBB; 20]);
        storage.push(&data_buffer[0..20], false).await.unwrap();

        // There's now an unused gap at the end of the first page

        assert_eq!(
            storage.pop(&mut data_buffer).await.unwrap().unwrap(),
            &[0xAA; 20]
        );

        assert_eq!(
            storage.pop(&mut data_buffer).await.unwrap().unwrap(),
            &[0xBB; 20]
        );
    }

    #[test]
    async fn search_pages() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );

        storage.inner.close_page(0).await.unwrap();
        storage.inner.close_page(1).await.unwrap();
        storage.inner.partial_close_page(2).await.unwrap();

        assert_eq!(storage.find_youngest_page().await.unwrap(), 2);
        assert_eq!(storage.find_oldest_page().await.unwrap(), 0);
    }

    #[test]
    async fn store_too_big_item() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );

        storage
            .push(&AlignedBuf([0; 1024 - 4 * 2 - 8]), false)
            .await
            .unwrap();

        assert_eq!(
            storage
                .push(&AlignedBuf([0; 1024 - 4 * 2 - 8 + 1]), false,)
                .await,
            Err(Error::ItemTooBig)
        );
    }

    #[test]
    async fn push_on_single_page() {
        let mut storage = QueueStorage::new(
            mock_flash::MockFlashBase::<1, 4, 256>::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x400) },
            Cache::new_uncached(),
        );

        for _ in 0..100 {
            match storage.push(&AlignedBuf([0, 1, 2, 3, 4]), true).await {
                Ok(_) => {}
                Err(e) => {
                    println!("{}", storage.print_items().await);
                    panic!("{e}");
                }
            }
        }
    }

    #[test]
    async fn push_pop_on_single_page_without_overwrite() {
        let mut storage = QueueStorage::new(
            mock_flash::MockFlashBase::<1, 4, 1024>::new(WriteCountCheck::Twice, None, true),
            QueueConfig::new(0x0000..0x1000),
            Cache::new_uncached(),
        );
        let mut buf = [0; 80];

        for i in 0..2000 {
            match storage.push(&AlignedBuf([0xAA; 32]), false).await {
                Ok(_) => {}
                Err(e) => {
                    println!("{}", storage.print_items().await);
                    panic!("push #{i} failed on an empty queue: {e}");
                }
            }
            assert_eq!(
                storage.pop(&mut buf).await.unwrap(),
                Some(&mut [0xAA; 32][..])
            );
            assert_eq!(storage.peek(&mut buf).await.unwrap(), None);
        }
    }

    #[test]
    async fn bookmark_finds_pushed_items() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        let mut iterator = storage.iter().await.unwrap();
        let mut bookmark = iterator.bookmark();

        for i in 0..100u8 {
            storage.push(&AlignedBuf([i; 20]), false).await.unwrap();

            let mut iterator = bookmark.iter(&mut storage).unwrap();
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &[i; 20]
            );
            assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
            bookmark = iterator.bookmark();
        }

        let mut iterator = storage.iter().await.unwrap();
        for i in 0..100u8 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &[i; 20]
            );
        }
        assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
    }

    #[test]
    async fn bookmark_invalid_when_reached() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        let item = |i: u8| AlignedBuf([i; 1000]);

        for i in 0..4 {
            storage.push(&item(i), false).await.unwrap();
        }

        let mut iterator = storage.iter().await.unwrap();
        for i in 0..3 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &item(i)[..]
            );
        }
        let bookmark = iterator.bookmark();

        storage.push(&item(4), true).await.unwrap();
        storage.push(&item(5), true).await.unwrap();

        let mut iterator = bookmark.iter(&mut storage).unwrap();
        for i in 3..6 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &item(i)[..]
            );
        }
        assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());

        let bookmark = iterator.bookmark();
        for i in 6..9 {
            storage.push(&item(i), true).await.unwrap();
        }
        let mut iterator = bookmark.iter(&mut storage).unwrap();
        for i in 6..9 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &item(i)[..]
            );
        }
        assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());

        let bookmark = iterator.bookmark();
        for i in 9..13 {
            storage.push(&item(i), true).await.unwrap();
        }
        assert_eq!(
            bookmark.iter(&mut storage).unwrap_err(),
            BookmarkError::Invalid
        );
    }

    #[test]
    async fn bookmark_invalid_after_erase_all() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        storage.push(&AlignedBuf([0; 20]), false).await.unwrap();

        let mut iterator = storage.iter().await.unwrap();
        iterator.next(&mut data_buffer).await.unwrap().unwrap();
        let bookmark = iterator.bookmark();

        storage.erase_all().await.unwrap();
        storage.push(&AlignedBuf([1; 20]), false).await.unwrap();

        assert_eq!(
            bookmark.iter(&mut storage).unwrap_err(),
            BookmarkError::Invalid
        );
    }

    #[test]
    async fn bookmark_does_not_erase_reused_page() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        let item = |i: u8| AlignedBuf([i; 1000]);

        for i in 0..4 {
            storage.push(&item(i), false).await.unwrap();
        }

        let mut iterator = storage.iter().await.unwrap();
        iterator
            .next(&mut data_buffer)
            .await
            .unwrap()
            .unwrap()
            .pop()
            .await
            .unwrap();
        let bookmark = iterator.bookmark();

        storage.push(&item(4), false).await.unwrap();

        assert_eq!(
            bookmark.iter(&mut storage).unwrap_err(),
            BookmarkError::Invalid
        );

        let mut iterator = storage.iter().await.unwrap();
        for i in 1..5 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &item(i)[..]
            );
        }
        assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
    }

    #[test]
    async fn bookmark_reused_after_iterating_past_it() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        for i in 0..4u8 {
            storage.push(&AlignedBuf([i; 20]), false).await.unwrap();
        }

        let mut iterator = storage.iter().await.unwrap();
        iterator.next(&mut data_buffer).await.unwrap().unwrap();
        let bookmark = iterator.bookmark();

        iterator.next(&mut data_buffer).await.unwrap().unwrap();
        iterator
            .next(&mut data_buffer)
            .await
            .unwrap()
            .unwrap()
            .pop()
            .await
            .unwrap();

        for _ in 0..2 {
            let mut iterator = bookmark.iter(&mut storage).unwrap();
            for i in [1, 3] {
                assert_eq!(
                    &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                    &[i; 20]
                );
            }
            assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
        }
    }

    #[test]
    async fn multiple_bookmarks_invalidated_one_by_one() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        let item = |i: u8| AlignedBuf([i; 1000]);

        for i in 0..4 {
            storage.push(&item(i), false).await.unwrap();
        }

        let mut iterator = storage.iter().await.unwrap();
        iterator.next(&mut data_buffer).await.unwrap().unwrap();
        let bookmark_page_0 = iterator.bookmark();
        iterator.next(&mut data_buffer).await.unwrap().unwrap();
        let bookmark_page_1 = iterator.bookmark();
        iterator.next(&mut data_buffer).await.unwrap().unwrap();
        let bookmark_page_2 = iterator.bookmark();

        for (bookmark, expected_items) in [
            (&bookmark_page_0, 1..4),
            (&bookmark_page_1, 2..4),
            (&bookmark_page_2, 3..4),
        ] {
            let mut iterator = bookmark.iter(&mut storage).unwrap();
            for i in expected_items {
                assert_eq!(
                    &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                    &item(i)[..]
                );
            }
            assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
        }

        storage.push(&item(4), true).await.unwrap();

        assert_eq!(
            bookmark_page_0.iter(&mut storage).unwrap_err(),
            BookmarkError::Invalid
        );
        for (bookmark, expected_items) in [(&bookmark_page_1, 2..5), (&bookmark_page_2, 3..5)] {
            let mut iterator = bookmark.iter(&mut storage).unwrap();
            for i in expected_items {
                assert_eq!(
                    &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                    &item(i)[..]
                );
            }
            assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
        }

        storage.push(&item(5), true).await.unwrap();

        assert_eq!(
            bookmark_page_0.iter(&mut storage).unwrap_err(),
            BookmarkError::Invalid
        );
        assert_eq!(
            bookmark_page_1.iter(&mut storage).unwrap_err(),
            BookmarkError::Invalid
        );
        let mut iterator = bookmark_page_2.iter(&mut storage).unwrap();
        for i in 3..6 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &item(i)[..]
            );
        }
        assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
    }

    #[test]
    async fn tail_is_empty_and_finds_pushed_items() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        let empty_queue_tail = storage.tail().await.unwrap();
        assert!(
            empty_queue_tail
                .iter(&mut storage)
                .unwrap()
                .next(&mut data_buffer)
                .await
                .unwrap()
                .is_none()
        );

        // The items are pushed one by one, so the tail is taken at every position in a page including a full page
        for i in 0..100u8 {
            let tail = storage.tail().await.unwrap();
            assert!(
                tail.iter(&mut storage)
                    .unwrap()
                    .next(&mut data_buffer)
                    .await
                    .unwrap()
                    .is_none(),
                "At {i}"
            );

            storage.push(&AlignedBuf([i; 20]), false).await.unwrap();

            let mut iterator = tail.iter(&mut storage).unwrap();
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &[i; 20],
                "At {i}"
            );
            assert!(
                iterator.next(&mut data_buffer).await.unwrap().is_none(),
                "At {i}"
            );
        }

        let mut iterator = empty_queue_tail.iter(&mut storage).unwrap();
        for i in 0..100u8 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &[i; 20],
                "At {i}"
            );
        }
        assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
    }

    #[test]
    async fn tail_invalid_when_overwritten() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        // Every page fits exactly one of these items
        let item = |i: u8| AlignedBuf([i; 1000]);

        storage.push(&item(0), false).await.unwrap();
        storage.push(&item(1), false).await.unwrap();

        // The tail is on page 1
        let tail = storage.tail().await.unwrap();

        // These go to page 2, 3 and 0
        for i in 2..5 {
            storage.push(&item(i), true).await.unwrap();
        }
        let mut iterator = tail.iter(&mut storage).unwrap();
        for i in 2..5 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &item(i)[..],
                "At {i}"
            );
        }
        assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());

        // This overwrites page 1
        storage.push(&item(5), true).await.unwrap();
        assert_eq!(tail.iter(&mut storage).unwrap_err(), BookmarkError::Invalid);
    }

    #[test]
    async fn previous_page_start_walks_back_to_oldest_page() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        // The tail of an empty queue is at the start of the oldest page
        let empty_queue_tail = storage.tail().await.unwrap();
        assert!(
            empty_queue_tail
                .previous_page_start(&storage)
                .unwrap()
                .is_none()
        );

        // These items span three pages and the last page is not full
        for i in 0..100u8 {
            storage.push(&AlignedBuf([i; 20]), false).await.unwrap();
        }

        let mut bookmark = storage.tail().await.unwrap();
        let mut previous_first_item = 100;
        let mut page_starts = 0;

        while let Some(page_start) = bookmark.previous_page_start(&storage).unwrap() {
            bookmark = page_start;
            page_starts += 1;

            // From every earlier page start we get more items and they still run up to the newest one
            let mut iterator = bookmark.iter(&mut storage).unwrap();
            let first_item = iterator.next(&mut data_buffer).await.unwrap().unwrap()[0];
            assert!(
                first_item < previous_first_item,
                "At page start {page_starts}"
            );
            for i in first_item + 1..100 {
                assert_eq!(
                    &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                    &[i; 20],
                    "At page start {page_starts}, item {i}"
                );
            }
            assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());

            previous_first_item = first_item;
        }

        // The first step went to the start of the page the tail is on, so every page has been visited
        assert_eq!(previous_first_item, 0);
        assert_eq!(page_starts, 3);
    }

    #[test]
    async fn previous_page_start_on_single_used_page() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        for i in 0..3u8 {
            storage.push(&AlignedBuf([i; 20]), false).await.unwrap();
        }

        let tail = storage.tail().await.unwrap();
        let page_start = tail.previous_page_start(&storage).unwrap().unwrap();
        assert!(page_start.previous_page_start(&storage).unwrap().is_none());

        let mut iterator = page_start.iter(&mut storage).unwrap();
        for i in 0..3u8 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &[i; 20],
                "At {i}"
            );
        }
        assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
    }

    #[test]
    async fn bookmarks_invalid_after_failed_page_erase() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        // Every page fits exactly one of these items
        let item = |i: u8| AlignedBuf([i; 1000]);

        for i in 0..4 {
            storage.push(&item(i), false).await.unwrap();
        }

        let tail = storage.tail().await.unwrap();
        let page_3 = tail.previous_page_start(&storage).unwrap().unwrap();
        let page_2 = page_3.previous_page_start(&storage).unwrap().unwrap();
        let page_1 = page_2.previous_page_start(&storage).unwrap().unwrap();

        // Page 0 has no data left, so the next push erases it. We make that erase fail
        storage.pop(&mut data_buffer).await.unwrap().unwrap();
        storage.flash().bytes_until_shutoff = Some(0);
        assert!(matches!(
            storage.push(&item(4), false).await,
            Err(Error::Storage { .. })
        ));

        // It's unknown if the page has been erased, so no bookmark can be trusted anymore
        for bookmark in [&tail, &page_3, &page_2, &page_1] {
            assert_eq!(
                bookmark.iter(&mut storage).unwrap_err(),
                BookmarkError::Invalid
            );
        }

        storage.push(&item(4), false).await.unwrap();

        for bookmark in [&tail, &page_3, &page_2, &page_1] {
            assert_eq!(
                bookmark.iter(&mut storage).unwrap_err(),
                BookmarkError::Invalid
            );
        }

        // New bookmarks see the queue as it is now: page 1 is the oldest page and page 0 the youngest
        let tail = storage.tail().await.unwrap();
        let page_0 = tail.previous_page_start(&storage).unwrap().unwrap();
        let page_3 = page_0.previous_page_start(&storage).unwrap().unwrap();
        let page_2 = page_3.previous_page_start(&storage).unwrap().unwrap();
        let page_1 = page_2.previous_page_start(&storage).unwrap().unwrap();
        assert!(page_1.previous_page_start(&storage).unwrap().is_none());

        let mut iterator = page_1.iter(&mut storage).unwrap();
        for i in 1..5 {
            assert_eq!(
                &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                &item(i)[..],
                "At {i}"
            );
        }
        assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
    }

    #[test]
    async fn previous_page_start_stops_at_overwritten_page() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut data_buffer = AlignedBuf([0; 1024]);

        // Every page fits exactly one of these items
        let item = |i: u8| AlignedBuf([i; 1000]);

        for i in 0..4 {
            storage.push(&item(i), false).await.unwrap();
        }

        // The tail is behind the item on page 3
        let tail = storage.tail().await.unwrap();
        let page_3 = tail.previous_page_start(&storage).unwrap().unwrap();
        let page_2 = page_3.previous_page_start(&storage).unwrap().unwrap();
        let page_1 = page_2.previous_page_start(&storage).unwrap().unwrap();
        let page_0 = page_1.previous_page_start(&storage).unwrap().unwrap();
        assert!(page_0.previous_page_start(&storage).unwrap().is_none());

        for (first_item, page_start) in [&page_0, &page_1, &page_2, &page_3].iter().enumerate() {
            let mut iterator = page_start.iter(&mut storage).unwrap();
            for i in first_item as u8..4 {
                assert_eq!(
                    &*iterator.next(&mut data_buffer).await.unwrap().unwrap(),
                    &item(i)[..],
                    "At page {first_item}, item {i}"
                );
            }
            assert!(iterator.next(&mut data_buffer).await.unwrap().is_none());
        }

        // This overwrites page 0, so page 1 is now the oldest page
        storage.push(&item(4), true).await.unwrap();

        assert_eq!(
            page_0.previous_page_start(&storage).err(),
            Some(BookmarkError::Invalid)
        );
        assert!(page_1.previous_page_start(&storage).unwrap().is_none());
        assert!(page_2.previous_page_start(&storage).unwrap().is_some());
    }

    #[test]
    async fn bookmark_wrong_storage_after_recreate() {
        let mut storage = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );

        let bookmark = storage.iter().await.unwrap().bookmark();

        let (flash, cache) = storage.destroy();
        let mut storage =
            QueueStorage::new(flash, const { QueueConfig::new(0x000..0x1000) }, cache);

        assert_eq!(
            bookmark.iter(&mut storage).unwrap_err(),
            BookmarkError::WrongStorage
        );

        let bookmark = storage.iter().await.unwrap().bookmark();
        assert!(bookmark.iter(&mut storage).is_ok());
    }

    #[test]
    async fn bookmark_wrong_storage_other_instance() {
        let mut storage_a = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );
        let mut storage_b = QueueStorage::new(
            MockFlashBig::new(WriteCountCheck::Twice, None, true),
            const { QueueConfig::new(0x000..0x1000) },
            Cache::new_uncached(),
        );

        let bookmark_a = storage_a.iter().await.unwrap().bookmark();
        assert_eq!(
            bookmark_a.iter(&mut storage_b).unwrap_err(),
            BookmarkError::WrongStorage
        );

        let tail_a = storage_a.tail().await.unwrap();
        assert_eq!(
            tail_a.iter(&mut storage_b).unwrap_err(),
            BookmarkError::WrongStorage
        );
        assert_eq!(
            tail_a.previous_page_start(&storage_b).err(),
            Some(BookmarkError::WrongStorage)
        );

        let bookmark_a = storage_a.iter().await.unwrap().bookmark();
        let bookmark_b = storage_b.iter().await.unwrap().bookmark();
        assert_eq!(
            bookmark_a.iter(&mut storage_b).unwrap_err(),
            BookmarkError::WrongStorage
        );
        assert_eq!(
            bookmark_b.iter(&mut storage_a).unwrap_err(),
            BookmarkError::WrongStorage
        );
    }
}

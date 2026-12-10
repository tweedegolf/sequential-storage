//! Implementation for the [`Bookmark`] system for queues

use core::marker::PhantomData;

use embedded_storage_async::nor_flash::NorFlash;

use crate::{
    cache::{CacheImpl, SealedCacheImpl, SealedKeyCacheImpl},
    calculate_page_index,
    queue::NextAddress,
};

/// A cache wrapper that allows the creation of [`Bookmark`]s.
/// The `N` const generic is the amount of active bookmarks the cache is able to track.
///
/// All other cache properties are from the inner cache.
pub struct BookmarksCache<const N: usize, C: CacheImpl<KEY>, KEY> {
    inner: C,
    bookmark_slots: [BookmarkSlot; N],
    _phantom: PhantomData<KEY>,
}

impl<const N: usize, C: CacheImpl<KEY>, KEY> BookmarksCache<N, C, KEY> {
    /// Create a new instance that wraps the given cache
    pub const fn new(inner: C) -> Self {
        Self {
            inner,
            bookmark_slots: [BookmarkSlot::Empty; _],
            _phantom: PhantomData,
        }
    }
}

/// A bookmark that keeps track of a position in the queue.
///
/// Create a bookmark using [`iter.bookmark`](crate::queue::QueueIterator::bookmark).
///
/// After you're done with a bookmark, you need to manually destroy it using [`destroy_bookmark`](crate::queue::QueueStorage::destroy_bookmark)
/// to signal to the cache that the bookmark slot is ready to be reused. Dropping the bookmark is fine, but the slot won't be freed.
///
/// <div class="warning">
/// A bookmark is only valid for the storage it was created from.
/// If you're using multiple storage instances, take extra care to not mix the bookmarks or you might read corrupted data.
/// </div>
#[derive(Debug)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct Bookmark {
    index: usize,
}

impl Drop for Bookmark {
    #[track_caller]
    fn drop(&mut self) {
        #[cfg(feature = "defmt")]
        defmt::warn!(
            "sequential-storage bookmark is dropped. This will keep a bookmark slot occupied. You need to manually destroy the bookmark on the storage you got it from"
        );
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BookmarkSlot {
    Empty,
    Active(NextAddress),
    Expired,
}

#[allow(private_bounds)]
/// A [CacheImpl] that also carries bookmark info.
///
/// Implemented by [BookmarksCache].
pub trait BookmarksCacheImpl: SealedBookmarksCacheImpl {}
pub(crate) trait SealedBookmarksCacheImpl {
    fn create_bookmark(&mut self, item_address: NextAddress) -> Option<Bookmark>;
    fn destroy_bookmark(&mut self, instance: Bookmark);
    fn get_bookmark_item(&self, instance: &Bookmark) -> Option<NextAddress>;
}

impl<const N: usize, C: CacheImpl<KEY>, KEY> BookmarksCacheImpl for BookmarksCache<N, C, KEY> {}
impl<const N: usize, C: CacheImpl<KEY>, KEY> SealedBookmarksCacheImpl
    for BookmarksCache<N, C, KEY>
{
    fn create_bookmark(&mut self, item_address: NextAddress) -> Option<Bookmark> {
        for (index, slot) in self.bookmark_slots.iter_mut().enumerate() {
            if matches!(slot, BookmarkSlot::Empty) {
                *slot = BookmarkSlot::Active(item_address);
                return Some(Bookmark { index });
            }
        }

        None
    }

    fn destroy_bookmark(&mut self, instance: Bookmark) {
        debug_assert_ne!(self.bookmark_slots[instance.index], BookmarkSlot::Empty);
        self.bookmark_slots[instance.index] = BookmarkSlot::Empty;
    }

    fn get_bookmark_item(&self, instance: &Bookmark) -> Option<NextAddress> {
        match &self.bookmark_slots[instance.index] {
            BookmarkSlot::Empty => {
                if cfg!(debug_assertions) {
                    panic!("getting an empty bookmark. This should not be possible");
                }
                None
            }
            BookmarkSlot::Active(address) => Some(*address),
            BookmarkSlot::Expired => None,
        }
    }
}

impl<const N: usize, C: CacheImpl<KEY>, KEY> CacheImpl<KEY> for BookmarksCache<N, C, KEY> {}
impl<const N: usize, C: CacheImpl<KEY>, KEY> SealedCacheImpl for BookmarksCache<N, C, KEY> {
    fn is_dirty(&mut self) -> bool {
        self.inner.is_dirty()
    }

    fn mark_dirty(&mut self) {
        self.inner.mark_dirty()
    }

    fn unmark_dirty(&mut self) {
        self.inner.unmark_dirty()
    }

    fn get_page_state(&mut self, page_index: usize) -> Option<crate::PageState> {
        self.inner.get_page_state(page_index)
    }

    fn notice_page_state<S: NorFlash>(
        &mut self,
        page_index: usize,
        new_state: crate::PageState,
        flash_range: core::ops::Range<u32>,
        dirty: bool,
    ) {
        self.inner
            .notice_page_state::<S>(page_index, new_state, flash_range.clone(), dirty);

        if dirty && new_state == crate::PageState::Open {
            let page_start_address = flash_range.start + (page_index * S::ERASE_SIZE) as u32;
            let next_page_start_address =
                flash_range.start + ((page_index + 1) * S::ERASE_SIZE) as u32;
            let page_count = flash_range.len() / S::ERASE_SIZE;
            let previous_page_index = match page_index.checked_sub(1) {
                Some(new_page_index) => new_page_index,
                None => page_count - 1,
            };

            for slot in &mut self.bookmark_slots {
                if let BookmarkSlot::Active(bm_address) = *slot {
                    match bm_address {
                        NextAddress::Address(addr)
                            if addr >= page_start_address && addr < next_page_start_address =>
                        {
                            *slot = BookmarkSlot::Expired;
                        }
                        NextAddress::PageAfter(prev_page) if prev_page == previous_page_index => {
                            *slot = BookmarkSlot::Expired
                        }
                        _ => continue,
                    }
                }
            }
        }
    }

    fn first_item_after_erased(&mut self, page_index: usize) -> Option<u32> {
        self.inner.first_item_after_erased(page_index)
    }

    fn first_item_after_written(&mut self, page_index: usize) -> Option<u32> {
        self.inner.first_item_after_written(page_index)
    }

    fn notice_item_written<S: NorFlash>(
        &mut self,
        flash_range: core::ops::Range<u32>,
        item_address: u32,
        item_header: &crate::item::ItemHeader,
    ) {
        self.inner
            .notice_item_written::<S>(flash_range, item_address, item_header);
    }

    fn notice_item_erased<S: NorFlash>(
        &mut self,
        flash_range: core::ops::Range<u32>,
        item_address: u32,
        item_header: &crate::item::ItemHeader,
    ) {
        self.inner
            .notice_item_erased::<S>(flash_range.clone(), item_address, item_header);

        let item_page_index = calculate_page_index::<S>(flash_range.clone(), item_address);
        let page_count = flash_range.len() / S::ERASE_SIZE;
        let previous_page_index = match item_page_index.checked_sub(1) {
            Some(new_page_index) => new_page_index,
            None => page_count - 1,
        };
        let is_first_item_on_page = item_address
            == crate::page_data_start_address::<S>(flash_range.clone(), item_page_index);

        for slot in &mut self.bookmark_slots {
            if let BookmarkSlot::Active(bm_address) = *slot {
                if bm_address == NextAddress::Address(item_address)
                    || (is_first_item_on_page
                        && bm_address == NextAddress::PageAfter(previous_page_index))
                {
                    *slot = BookmarkSlot::Expired;
                }
            }
        }
    }

    fn invalidate_cache_state(&mut self) {
        self.inner.invalidate_cache_state();

        for slot in &mut self.bookmark_slots {
            if matches!(slot, BookmarkSlot::Active(_)) {
                *slot = BookmarkSlot::Expired;
            }
        }
    }
}
impl<const N: usize, C: CacheImpl<KEY>, KEY> SealedKeyCacheImpl<KEY> for BookmarksCache<N, C, KEY> {
    fn key_location(&mut self, key: &KEY) -> Option<u32> {
        self.inner.key_location(key)
    }

    fn notice_key_location(&mut self, key: &KEY, item_address: u32, dirty: bool) {
        self.inner.notice_key_location(key, item_address, dirty);
    }

    fn notice_key_erased(&mut self, key: &KEY) {
        self.inner.notice_key_erased(key);
    }
}

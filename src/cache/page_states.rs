//! Implementation of page state caching

#[cfg(feature = "alloc")]
extern crate alloc;

use core::fmt::Debug;

use crate::PageState;

pub(crate) trait SealedPageStatesCache {
    fn get_page_state(&self, page_index: usize) -> Option<PageState>;
    fn notice_page_state(&mut self, page_index: usize, new_state: PageState);
    fn invalidate_cache_state(&mut self);
}

/// A cache that caches the states for all pages
#[allow(private_bounds)]
pub trait PageStatesCache: SealedPageStatesCache {}

/// A cache that uses knowledge about the typical layout of pages.
///
/// Use the [ArrayPageStates] cache or [HeapPageStates] cache when you have fewer than ~32 pages.
///
/// The layout is always as follows:
/// - X amount of closed pages
/// - Y amount of open pages
///   - Y is at least 1
///   - One of the open pages may be partial
/// - If a partial page is present, it's in the order ascending page indices: `Closed` -> `Partial` -> `Open`
///
/// The idea is to have an anchor which is the first open page (which may be the partial open page)
/// and then keep track of the amount of open pages in front and the amount of closed pages behind it.
///
/// We know the anchor for sure when we find a partial open page.
/// Since sequential-storage always iterates going forward and never back, we can have a 'guessed' anchor
/// if we find the first open page. But when the anchor is guessed, we need to be a little pessimistic.
///
/// Thus, this cache isn't able to remember every page state in every situation, but this is only the case when
/// the anchor hasn't been found yet. When the cache is fully warm, it does have perfect knowledge.
///
/// We don't have to care about corruption, because when corruption is repaired the cache is invalidated.
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct CalculatedPageStates {
    page_count: usize,
    anchor: AnchorState,
    closed_pages: usize,
    open_pages: usize,
}

#[cfg_attr(feature = "defmt", derive(defmt::Format))]
#[derive(Debug, Clone, Copy)]
enum AnchorState {
    Unknown,
    // The last known closed page is tracked
    TrackingClosed(usize),
    // The first known open page is tracked
    TrackingOpen(usize),
    // We know this is the definite open anchor (the page is open and the previous is or was closed)
    DefiniteOpen(usize),
}

impl Debug for CalculatedPageStates {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(
            f,
            "anchor: {:?}, open: {}, closed: {}, pages: [",
            self.anchor, self.open_pages, self.closed_pages
        )?;
        for i in 0..self.page_count {
            write!(
                f,
                "{}{i}: {:?}",
                if i == 0 { "" } else { ", " },
                self.get_page_state(i)
            )?;
        }
        write!(f, "]")?;

        Ok(())
    }
}

impl CalculatedPageStates {
    /// Create a new empty cache for the amount of pages
    pub const fn new(page_count: usize) -> Self {
        assert!(page_count > 0);
        Self {
            page_count,
            anchor: AnchorState::Unknown,
            closed_pages: 0,
            open_pages: 0,
        }
    }

    fn places_in_front_of_anchor(&self, page_index: usize, anchor: usize) -> usize {
        if page_index >= anchor {
            page_index - anchor
        } else {
            self.page_count - anchor + page_index
        }
    }

    fn places_behind_of_anchor(&self, page_index: usize, anchor: usize) -> usize {
        if page_index <= anchor {
            anchor - page_index
        } else {
            anchor + 1 + self.page_count - page_index
        }
    }
}

impl SealedPageStatesCache for CalculatedPageStates {
    fn get_page_state(&self, page_index: usize) -> Option<PageState> {
        match self.anchor {
            AnchorState::Unknown => None,
            AnchorState::TrackingClosed(closed_anchor) => {
                if self.places_behind_of_anchor(page_index, closed_anchor) < self.closed_pages {
                    Some(PageState::Closed)
                } else {
                    None
                }
            }
            AnchorState::TrackingOpen(open_anchor) => {
                if self.places_in_front_of_anchor(page_index, open_anchor) < self.open_pages {
                    Some(PageState::Open)
                } else {
                    None
                }
            }
            AnchorState::DefiniteOpen(anchor) => {
                if self.places_in_front_of_anchor(page_index, anchor) < self.open_pages {
                    Some(PageState::Open)
                } else if self.places_behind_of_anchor(page_index, anchor) <= self.closed_pages {
                    Some(PageState::Closed)
                } else {
                    None
                }
            }
        }
    }

    fn notice_page_state(&mut self, page_index: usize, new_state: PageState) {
        #[cfg(fuzzing)]
        eprintln!("Noticing page state: {page_index} -> {new_state:?}");
        #[cfg(fuzzing)]
        eprintln!("Before {self:?}");

        match new_state {
            PageState::Undefined => {
                // No information to be gained. Ignore
            }
            PageState::Closed => {
                match self.anchor {
                    AnchorState::Unknown => {
                        self.anchor = AnchorState::TrackingClosed(page_index);
                        self.closed_pages = 1;
                    }
                    AnchorState::TrackingClosed(anchor) => {
                        if page_index == (anchor + 1) % self.page_count {
                            // This is the next closed page
                            self.anchor = AnchorState::TrackingClosed(page_index);
                            self.closed_pages += (self.closed_pages + 1).min(self.page_count);
                        }
                    }
                    AnchorState::TrackingOpen(anchor) => {
                        let next_page = (page_index + 1) % self.page_count;
                        if self.open_pages == self.page_count {
                            // All full
                            self.anchor = AnchorState::DefiniteOpen(next_page);
                            self.closed_pages = 1;
                            self.open_pages -= 1;
                        } else if next_page == anchor {
                            // This is the closed page before the open page
                            self.anchor = AnchorState::DefiniteOpen(anchor);
                            self.closed_pages = 1;
                        }
                    }
                    AnchorState::DefiniteOpen(anchor) => {
                        if page_index == anchor {
                            self.anchor = AnchorState::DefiniteOpen(anchor + 1 % self.page_count);
                            self.open_pages -= 1;
                            self.closed_pages += 1;
                        } else {
                            self.closed_pages = self
                                .closed_pages
                                .max(self.places_behind_of_anchor(page_index, anchor));
                        }
                    }
                }
            }
            PageState::Open => {
                match self.anchor {
                    AnchorState::Unknown => {
                        self.anchor = AnchorState::TrackingOpen(page_index);
                        self.open_pages = 1;
                    }
                    AnchorState::TrackingClosed(anchor) => {
                        if page_index == (anchor + 1) % self.page_count {
                            // This is the open page after the closed page
                            self.anchor = AnchorState::DefiniteOpen(page_index);
                            self.open_pages = 1;
                        }
                    }
                    AnchorState::TrackingOpen(anchor) => {
                        if (page_index + 1) % self.page_count == anchor {
                            self.anchor = AnchorState::TrackingOpen(page_index);
                            self.open_pages = (self.open_pages + 1).min(self.page_count);
                        } else if page_index == (anchor + self.open_pages) % self.page_count {
                            self.open_pages = (self.open_pages + 1).min(self.page_count);
                        }
                    }
                    AnchorState::DefiniteOpen(anchor) => {
                        if (page_index + self.closed_pages) % self.page_count == anchor {
                            // First closed page is opened
                            self.closed_pages -= 1;
                            self.open_pages += 1;
                        } else {
                            self.open_pages = self
                                .open_pages
                                .min(self.places_in_front_of_anchor(page_index, anchor) + 1)
                        }
                    }
                }
            }
        }

        #[cfg(fuzzing)]
        eprintln!("Afterwards {self:?}");
    }

    fn invalidate_cache_state(&mut self) {
        *self = Self {
            page_count: self.page_count,
            ..Self::new(0)
        };
    }
}
impl PageStatesCache for CalculatedPageStates {}

/// A cache that stores page states in an array.
#[derive(Debug)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct ArrayPageStates<const PAGE_COUNT: usize> {
    pages: [Option<PageState>; PAGE_COUNT],
}

impl<const PAGE_COUNT: usize> ArrayPageStates<PAGE_COUNT> {
    /// Create a new empty cache
    pub const fn new() -> Self {
        Self {
            pages: [None; PAGE_COUNT],
        }
    }
}

impl<const PAGE_COUNT: usize> Default for ArrayPageStates<PAGE_COUNT> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const PAGE_COUNT: usize> SealedPageStatesCache for ArrayPageStates<PAGE_COUNT> {
    fn get_page_state(&self, page_index: usize) -> Option<PageState> {
        self.pages[page_index]
    }

    fn notice_page_state(&mut self, page_index: usize, new_state: PageState) {
        self.pages[page_index] = Some(new_state);
    }

    fn invalidate_cache_state(&mut self) {
        for page in self.pages.iter_mut() {
            *page = None;
        }
    }
}
impl<const PAGE_COUNT: usize> PageStatesCache for ArrayPageStates<PAGE_COUNT> {}

#[cfg(feature = "alloc")]
/// A cache that stores page states in a vec.
#[derive(Debug)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub struct HeapPageStates {
    pages: alloc::vec::Vec<Option<PageState>>,
}

#[cfg(feature = "alloc")]
impl HeapPageStates {
    /// Create a new empty cache
    pub fn new(page_count: usize) -> Self {
        Self {
            pages: alloc::vec![None; page_count],
        }
    }
}

#[cfg(feature = "alloc")]
impl SealedPageStatesCache for HeapPageStates {
    fn get_page_state(&self, page_index: usize) -> Option<PageState> {
        self.pages[page_index]
    }

    fn notice_page_state(&mut self, page_index: usize, new_state: PageState) {
        self.pages[page_index] = Some(new_state);
    }

    fn invalidate_cache_state(&mut self) {
        for page in self.pages.iter_mut() {
            *page = None;
        }
    }
}
#[cfg(feature = "alloc")]
impl PageStatesCache for HeapPageStates {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn page_states_correct_from_erased() {
        let mut page_states = CalculatedPageStates::new(4);

        assert_eq!(page_states.get_page_state(0), None);
        assert_eq!(page_states.get_page_state(1), None);
        assert_eq!(page_states.get_page_state(2), None);
        assert_eq!(page_states.get_page_state(3), None);

        println!("{page_states:?}");
        page_states.notice_page_state(0, PageState::Open);
        println!("{page_states:?}");
        page_states.notice_page_state(1, PageState::Open);
        println!("{page_states:?}");
        page_states.notice_page_state(2, PageState::Open);
        println!("{page_states:?}");
        page_states.notice_page_state(3, PageState::Open);
        println!("{page_states:?}");

        assert_eq!(page_states.get_page_state(0), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(1), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(2), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(3), Some(PageState::Open));

        page_states.notice_page_state(0, PageState::Closed);
        println!("{page_states:?}");

        assert_eq!(page_states.get_page_state(0), Some(PageState::Closed));
        assert_eq!(page_states.get_page_state(1), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(2), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(3), Some(PageState::Open));

        page_states.notice_page_state(1, PageState::Closed);
        println!("{page_states:?}");

        assert_eq!(page_states.get_page_state(0), Some(PageState::Closed));
        assert_eq!(page_states.get_page_state(1), Some(PageState::Closed));
        assert_eq!(page_states.get_page_state(2), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(3), Some(PageState::Open));

        page_states.notice_page_state(0, PageState::Open);
        println!("{page_states:?}");

        assert_eq!(page_states.get_page_state(0), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(1), Some(PageState::Closed));
        assert_eq!(page_states.get_page_state(2), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(3), Some(PageState::Open));
    }

    // #[test]
    // fn page_states_correct_from_recover() {
    //     let mut page_states = CalculatedPageStates::new(4);

    //     println!("{page_states:?}");
    //     page_states.notice_page_state(3, PageState::Open);
    //     println!("{page_states:?}");
    //     page_states.notice_page_state(0, PageState::Closed);
    //     println!("{page_states:?}");
    //     page_states.notice_page_state(1, PageState::Closed);
    //     println!("{page_states:?}");
    //     page_states.notice_page_state(2, PageState::Closed);
    //     println!("{page_states:?}");

    //     assert_eq!(page_states.get_page_state(0), Some(PageState::Closed));
    //     assert_eq!(page_states.get_page_state(1), Some(PageState::Closed));
    //     assert_eq!(page_states.get_page_state(2), Some(PageState::Closed));
    //     assert_eq!(page_states.get_page_state(3), Some(PageState::Open));
    // }

    #[test]
    fn unknown_anchor_nones() {
        let page_states = CalculatedPageStates {
            page_count: 4,
            anchor: AnchorState::Unknown,
            closed_pages: 0,
            open_pages: 0,
        };

        assert_eq!(page_states.get_page_state(0), None);
        assert_eq!(page_states.get_page_state(1), None);
        assert_eq!(page_states.get_page_state(2), None);
        assert_eq!(page_states.get_page_state(3), None);
    }

    #[test]
    fn closed_tracking_anchor() {
        let page_states = CalculatedPageStates {
            page_count: 4,
            anchor: AnchorState::TrackingClosed(2),
            closed_pages: 2,
            open_pages: 0,
        };

        assert_eq!(page_states.get_page_state(0), None);
        assert_eq!(page_states.get_page_state(1), Some(PageState::Closed));
        assert_eq!(page_states.get_page_state(2), Some(PageState::Closed));
        assert_eq!(page_states.get_page_state(3), None);
    }

    #[test]
    fn open_tracking_anchor() {
        let page_states = CalculatedPageStates {
            page_count: 4,
            anchor: AnchorState::TrackingOpen(2),
            closed_pages: 0,
            open_pages: 2,
        };

        assert_eq!(page_states.get_page_state(0), None);
        assert_eq!(page_states.get_page_state(1), None);
        assert_eq!(page_states.get_page_state(2), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(3), Some(PageState::Open));
    }

    #[test]
    fn definite_tracking_anchor() {
        let page_states = CalculatedPageStates {
            page_count: 4,
            anchor: AnchorState::DefiniteOpen(2),
            closed_pages: 1,
            open_pages: 2,
        };

        assert_eq!(page_states.get_page_state(0), None);
        assert_eq!(page_states.get_page_state(1), Some(PageState::Closed));
        assert_eq!(page_states.get_page_state(2), Some(PageState::Open));
        assert_eq!(page_states.get_page_state(3), Some(PageState::Open));
    }
}

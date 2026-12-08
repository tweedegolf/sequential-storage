#![no_main]

use futures::executor::block_on;
use libfuzzer_sys::arbitrary::Arbitrary;
use libfuzzer_sys::fuzz_target;
use rand::{Rng, SeedableRng};
use sequential_storage::{
    cache::{
        page_pointers::{ArrayPagePointers, HeapPagePointers},
        page_states::{ArrayPageStates, CalculatedPageStates, HeapPageStates},
        Cache, CacheImpl, Uncached,
    },
    mock_flash::{MockFlashBase, MockFlashError, Operation, WriteCountCheck},
    queue::{BookmarkError, QueueBookmark, QueueConfig, QueueStorage},
    Error,
};
use std::{collections::VecDeque, fmt::Debug};

const MAX_VALUE_SIZE: usize = u8::MAX as usize;

const PAGES: usize = 4;
const WORD_SIZE: usize = 4;
const WORDS_PER_PAGE: usize = 256;
const MAX_BOOKMARKS: usize = 8;

fuzz_target!(|data: Input| match data.cache_type {
    CacheType::NoCache => fuzz(data, Cache::new(Uncached, Uncached, Uncached)),
    CacheType::CalculatedPageStateCache => fuzz(
        data,
        Cache::new(CalculatedPageStates::new(PAGES), Uncached, Uncached)
    ),
    CacheType::ArrayPageStateCache => fuzz(
        data,
        Cache::new(ArrayPageStates::<PAGES>::new(), Uncached, Uncached)
    ),
    CacheType::ArrayPagePointerCache => fuzz(
        data,
        Cache::new(Uncached, ArrayPagePointers::<PAGES>::new(), Uncached)
    ),
    CacheType::HeapPageStateCache => fuzz(
        data,
        Cache::new(HeapPageStates::new(PAGES), Uncached, Uncached)
    ),
    CacheType::HeapPagePointerCache => fuzz(
        data,
        Cache::new(Uncached, HeapPagePointers::new(PAGES), Uncached)
    ),
});

#[derive(Arbitrary, Debug, Clone)]
struct Input {
    seed: u64,
    fuel: u16,
    ops: Vec<Op>,
    cache_type: CacheType,
}

#[derive(Arbitrary, Debug, Clone)]
enum Op {
    Push(PushOp),
    Iterate(IterateOp),
    Peek,
    Pop,
    Tail,
    PreviousPageStart(u8),
}

#[derive(Arbitrary, Debug, Clone)]
struct IterateOp {
    pop_sequence: Vec<bool>,
    /// Start at this bookmark instead of at the oldest item
    from_bookmark: Option<u8>,
    /// Make a bookmark before doing this step of the pop sequence
    bookmark_at: Option<u8>,
}

#[derive(Arbitrary, Debug, Clone)]
struct PushOp {
    value_len: u8,
}

#[derive(Arbitrary, Debug, Clone)]
enum CacheType {
    NoCache,
    CalculatedPageStateCache,
    ArrayPageStateCache,
    ArrayPagePointerCache,
    HeapPageStateCache,
    HeapPagePointerCache,
}

#[repr(align(4))]
struct AlignedBuf([u8; MAX_VALUE_SIZE + 1]);

/// Every bookmark is stored together with the amount of items in the model that come after it
fn push_to_model<B>(order: &mut VecDeque<Vec<u8>>, bookmarks: &mut [(B, usize)], val: Vec<u8>) {
    order.push_back(val);
    for (_, items_after) in bookmarks {
        *items_after += 1;
    }
}

fn remove_from_model<B>(
    order: &mut VecDeque<Vec<u8>>,
    bookmarks: &mut [(B, usize)],
    index: usize,
) -> Option<Vec<u8>> {
    let items_after_removed = order.len().checked_sub(index + 1)?;
    for (_, items_after) in bookmarks {
        if items_after_removed < *items_after {
            *items_after -= 1;
        }
    }
    order.remove(index)
}

fn add_bookmark<B>(bookmarks: &mut Vec<(B, usize)>, bookmark: B, items_after: usize) {
    if bookmarks.len() == MAX_BOOKMARKS {
        bookmarks.swap_remove(0);
    }
    bookmarks.push((bookmark, items_after));
}

fn fuzz(ops: Input, cache: impl CacheImpl<()> + Debug) {
    let flash = MockFlashBase::<PAGES, WORD_SIZE, WORDS_PER_PAGE>::new(
        WriteCountCheck::Twice,
        Some(ops.fuel as u32),
        true,
    );
    let mut storage = QueueStorage::new(flash, const { QueueConfig::new(0x000..0x1000) }, cache);

    let mut order = VecDeque::new();
    let mut bookmarks = Vec::<(QueueBookmark<_, _>, usize)>::new();
    let mut buf = AlignedBuf([0; MAX_VALUE_SIZE + 1]);

    let mut rng = rand_pcg::Pcg32::seed_from_u64(ops.seed);

    #[cfg(fuzzing)]
    eprintln!("\n=== START ===\n");

    for mut op in ops.ops.into_iter() {
        #[cfg(fuzzing)]
        eprintln!("{}", block_on(storage.print_items()));
        #[cfg(fuzzing)]
        eprintln!("{:?}", storage.cache());
        #[cfg(fuzzing)]
        eprintln!("\n=== OP: {op:?} ===\n");

        match &mut op {
            Op::Push(op) => {
                let val: Vec<u8> = (0..op.value_len as usize % 16)
                    .map(|_| rng.random())
                    .collect();

                let max_fit = match block_on(storage.find_max_fit()) {
                    Ok(val) => val,
                    Err(Error::Corrupted {
                        backtrace: _backtrace,
                    }) => {
                        #[cfg(fuzzing)]
                        eprintln!("Corrupted when finding max! Originated from:\n{_backtrace:#}");
                        panic!("Corrupted!");
                    }
                    Err(e) => panic!("Error while finding max fit: {e:?}"),
                };

                buf.0[..val.len()].copy_from_slice(&val);
                match block_on(storage.push(&buf.0[..val.len()], false)) {
                    Ok(_) => {
                        if let Some(max_fit) = max_fit {
                            if val.len() > max_fit as usize {
                                panic!("Pushing succeeded while value was bigger than max fit");
                            }
                        } else {
                            panic!("Pushing succeeded while there was no fit");
                        }

                        push_to_model(&mut order, &mut bookmarks, val);
                    }
                    Err(Error::FullStorage) => {
                        if let Some(max_fit) = max_fit {
                            if val.len() <= max_fit as usize {
                                panic!("Got a wrong full storage");
                            }
                        }
                    }
                    Err(Error::Storage {
                        value: MockFlashError::EarlyShutoff(address, _),
                        backtrace: _backtrace,
                    }) => {
                        // We need to check if it managed to write
                        if let Some(true) = block_on(storage.flash().get_item_presence(address)) {
                            #[cfg(fuzzing)]
                            eprintln!("Early shutoff when pushing {val:?}! (but it still stored fully). Originated from:\n{_backtrace:#}");
                            push_to_model(&mut order, &mut bookmarks, val);
                        } else {
                            #[cfg(fuzzing)]
                            eprintln!("Early shutoff when pushing {val:?}! Originated from:\n{_backtrace:#}");
                        }
                    }
                    Err(Error::Corrupted {
                        backtrace: _backtrace,
                    }) => {
                        #[cfg(fuzzing)]
                        eprintln!("Corrupted when pushing! Originated from:\n{_backtrace:#}");
                        panic!("Corrupted!");
                    }
                    Err(e) => panic!("Error pushing to queue: {e:?}"),
                }
            }
            Op::Pop => {
                match block_on(storage.pop(&mut buf.0)) {
                    Ok(value) => {
                        assert_eq!(
                            value,
                            remove_from_model(&mut order, &mut bookmarks, 0).as_deref_mut()
                        );
                    }
                    Err(Error::Storage {
                        value: MockFlashError::EarlyShutoff(address, operation),
                        backtrace: _backtrace,
                    }) => {
                        #[cfg(fuzzing)]
                        eprintln!(
                            "Early shutoff when popping (single)! Originated from:\n{_backtrace:#}"
                        );

                        if operation != Operation::Erase
                            && !matches!(
                                block_on(storage.flash().get_item_presence(address)),
                                Some(true)
                            )
                        {
                            // The item is no longer readable here
                            remove_from_model(&mut order, &mut bookmarks, 0);
                        }
                    }
                    Err(Error::Corrupted {
                        backtrace: _backtrace,
                    }) => {
                        #[cfg(fuzzing)]
                        eprintln!(
                            "Corrupted when popping single! Originated from:\n{_backtrace:#}"
                        );
                        panic!("Corrupted!");
                    }
                    Err(e) => panic!("Error popping (single) from queue: {e:?}"),
                }
            }
            Op::Peek => match block_on(storage.peek(&mut buf.0)) {
                Ok(value) => {
                    assert_eq!(
                        value.map(|b| &b[..]),
                        order.front().as_ref().map(|target| target.as_slice())
                    );
                }
                Err(Error::Storage {
                    value: MockFlashError::EarlyShutoff(_, Operation::Erase),
                    backtrace: _backtrace,
                }) => {
                    #[cfg(fuzzing)]
                    eprintln!(
                                "Early shutoff when getting next iterator entry! Originated from:\n{_backtrace:#}"
                            );

                    break;
                }
                Err(Error::Corrupted {
                    backtrace: _backtrace,
                }) => {
                    #[cfg(fuzzing)]
                    eprintln!("Corrupted when peeking single! Originated from:\n{_backtrace:#}");
                    panic!("Corrupted!");
                }
                Err(e) => panic!("Error popping (single) from queue: {e:?}"),
            },
            Op::Iterate(IterateOp {
                pop_sequence,
                from_bookmark,
                bookmark_at,
            }) => {
                let from_bookmark = from_bookmark
                    .filter(|_| !bookmarks.is_empty())
                    .map(|index| index as usize % bookmarks.len());

                // `start` is the index in the model of the first item the iterator gives
                let (mut iterator, start) = match from_bookmark {
                    Some(index) => match bookmarks[index].0.iter(&mut storage) {
                        Ok(iterator) => (iterator, order.len() - bookmarks[index].1),
                        Err(BookmarkError::WrongStorage) => unreachable!(),
                        Err(BookmarkError::Invalid) => {
                            bookmarks.swap_remove(index);
                            continue;
                        }
                    },
                    None => match block_on(storage.iter()) {
                        Ok(val) => (val, 0),
                        Err(Error::Corrupted {
                            backtrace: _backtrace,
                        }) => {
                            #[cfg(fuzzing)]
                            eprintln!(
                            "Corrupted when creating iterator! Originated from:\n{_backtrace:#}"
                        );
                            panic!("Corrupted!");
                        }
                        Err(e) => panic!("Error while creating iterator: {e:?}"),
                    },
                };

                let mut popped_items = 0;
                for (i, do_pop) in pop_sequence.iter().enumerate() {
                    if *bookmark_at == Some(i as u8) {
                        add_bookmark(
                            &mut bookmarks,
                            iterator.bookmark(),
                            order.len().saturating_sub(start + i - popped_items),
                        );
                    }

                    match block_on(iterator.next(&mut buf.0)) {
                        Ok(Some(value)) => {
                            assert_eq!(
                                &*value,
                                order.get(start + i - popped_items).unwrap().as_slice()
                            );

                            if *do_pop {
                                #[cfg(fuzzing)]
                                eprintln!("Popping item at address: {}", value.address());

                                let popped = block_on(value.pop());

                                match popped {
                                    Ok(value) => {
                                        assert_eq!(
                                            value,
                                            order.get(start + i - popped_items).unwrap().as_slice()
                                        );

                                        remove_from_model(
                                            &mut order,
                                            &mut bookmarks,
                                            start + i - popped_items,
                                        )
                                        .unwrap();
                                        popped_items += 1;
                                    }
                                    Err(Error::Corrupted {
                                        backtrace: _backtrace,
                                    }) => {
                                        #[cfg(fuzzing)]
                                        eprintln!(
                                            "Corrupted when popping iterator entry! Originated from:\n{_backtrace:#}"
                                        );
                                        panic!("Corrupted!");
                                    }
                                    Err(Error::Storage {
                                        value: MockFlashError::EarlyShutoff(address, operation),
                                        backtrace: _backtrace,
                                    }) => {
                                        #[cfg(fuzzing)]
                                        eprintln!(
                                            "Early shutoff when popping iterator entry! Originated from:\n{_backtrace:#}"
                                        );

                                        if operation != Operation::Erase
                                            && !matches!(
                                                block_on(
                                                    storage.flash().get_item_presence(address)
                                                ),
                                                Some(true)
                                            )
                                        {
                                            // The item is no longer readable here
                                            remove_from_model(
                                                &mut order,
                                                &mut bookmarks,
                                                start + i - popped_items,
                                            )
                                            .unwrap();
                                        }

                                        break;
                                    }
                                    Err(e) => panic!("Error popping iterator entry: {e:?}"),
                                }
                            }
                        }
                        Ok(None) => {
                            assert_eq!(None, order.get(start + i - popped_items));
                        }
                        Err(Error::Storage {
                            value: MockFlashError::EarlyShutoff(address, operation),
                            backtrace: _backtrace,
                        }) => {
                            #[cfg(fuzzing)]
                            eprintln!(
                                "Early shutoff when getting next iterator entry! Originated from:\n{_backtrace:#}"
                            );

                            if operation != Operation::Erase
                                && !matches!(
                                    block_on(storage.flash().get_item_presence(address)),
                                    Some(true)
                                )
                            {
                                // The item is no longer readable here
                                remove_from_model(
                                    &mut order,
                                    &mut bookmarks,
                                    start + i - popped_items,
                                )
                                .unwrap();
                            }

                            break;
                        }
                        Err(Error::Corrupted {
                            backtrace: _backtrace,
                        }) => {
                            #[cfg(fuzzing)]
                            eprintln!("Corrupted when iterating! Originated from:\n{_backtrace:#}");
                            panic!("Corrupted!");
                        }
                        Err(e) => panic!("Error iterating queue: {e:#?}"),
                    }
                }
            }
            Op::Tail => match block_on(storage.tail()) {
                Ok(tail) => add_bookmark(&mut bookmarks, tail, 0),
                Err(Error::Storage {
                    value: MockFlashError::EarlyShutoff(_, _),
                    backtrace: _backtrace,
                }) => {
                    #[cfg(fuzzing)]
                    eprintln!("Early shutoff when getting tail! Originated from:\n{_backtrace:#}");
                }
                Err(Error::Corrupted {
                    backtrace: _backtrace,
                }) => {
                    #[cfg(fuzzing)]
                    eprintln!("Corrupted when getting tail! Originated from:\n{_backtrace:#}");
                    panic!("Corrupted!");
                }
                Err(e) => panic!("Error getting tail of queue: {e:?}"),
            },
            Op::PreviousPageStart(index) => {
                if bookmarks.is_empty() {
                    continue;
                }
                let index = *index as usize % bookmarks.len();

                let page_start = match bookmarks[index].0.previous_page_start(&storage) {
                    Ok(Some(page_start)) => page_start,
                    Ok(None) => continue,
                    Err(BookmarkError::WrongStorage) => unreachable!(),
                    Err(BookmarkError::Invalid) => {
                        bookmarks.swap_remove(index);
                        continue;
                    }
                };

                // The model doesn't know which item is the first of a page.
                // But everything from a page start must be exactly the newest items of the model.
                let mut items = Vec::new();
                let mut iterator = page_start.iter(&mut storage).unwrap();
                let reached_end = loop {
                    match block_on(iterator.next(&mut buf.0)) {
                        Ok(Some(value)) => items.push(value.to_vec()),
                        Ok(None) => break true,
                        Err(Error::Storage {
                            value: MockFlashError::EarlyShutoff(_, _),
                            backtrace: _backtrace,
                        }) => {
                            #[cfg(fuzzing)]
                            eprintln!(
                                "Early shutoff when iterating from page start! Originated from:\n{_backtrace:#}"
                            );
                            break false;
                        }
                        Err(Error::Corrupted {
                            backtrace: _backtrace,
                        }) => {
                            #[cfg(fuzzing)]
                            eprintln!(
                                "Corrupted when iterating from page start! Originated from:\n{_backtrace:#}"
                            );
                            panic!("Corrupted!");
                        }
                        Err(e) => panic!("Error iterating from page start: {e:#?}"),
                    }
                };

                if reached_end {
                    assert!(items.len() >= bookmarks[index].1);
                    assert!(items.len() <= order.len());
                    assert!(items
                        .iter()
                        .eq(order.iter().skip(order.len() - items.len())));

                    add_bookmark(&mut bookmarks, page_start, items.len());
                }
            }
        }
    }
}

//! Enumerate all maximum four-term-free sets in [0,n) and their triple counts.
//! Build with rustc -O --edition=2021. No external solver or sequence input is needed.

use std::error::Error;

type Mask = u128;
const MASK_BITS: usize = Mask::BITS as usize;
const WINDOW: usize = 16;
const CATALOGUE_LIMIT: usize = 256;

fn low_mask(len: usize) -> Mask {
    if len == 0 {
        0
    } else {
        Mask::MAX >> (MASK_BITS - len)
    }
}

/// alpha[B] is the maximum size of a four-term-free subset of the 16-bit mask B.
fn window_bounds() -> Vec<u8> {
    let mut alpha = vec![0u8; 1 << WINDOW];
    for mask in 1usize..alpha.len() {
        let mut best = mask.count_ones() as u8;
        for d in 1..=(WINDOW - 1) / 3 {
            let starts = mask & (mask >> d) & (mask >> (2 * d)) & (mask >> (3 * d));
            if starts != 0 {
                let start = starts.trailing_zeros() as usize;
                // Every admissible subset omits at least one term of this progression.
                best = (0..4)
                    .map(|j| alpha[mask ^ (1 << (start + j * d))])
                    .max()
                    .unwrap();
                break;
            }
        }
        alpha[mask] = best;
    }
    alpha
}

#[derive(Default)]
struct Extremizers {
    size: u32,
    count: u128,
    min_triples: u32,
    max_triples: u32,
    min_witness: Mask,
    max_witness: Mask,
    catalogue: Option<Vec<Mask>>,
}

impl Extremizers {
    fn record(&mut self, mask: Mask, size: u32, triples: u32) {
        if size < self.size {
            return;
        }
        if size > self.size || self.count == 0 {
            *self = Self {
                size,
                count: 1,
                min_triples: triples,
                max_triples: triples,
                min_witness: mask,
                max_witness: mask,
                catalogue: Some(vec![mask]),
            };
            return;
        }
        self.count += 1;
        if let Some(masks) = &mut self.catalogue {
            if masks.len() == CATALOGUE_LIMIT {
                self.catalogue = None;
            } else {
                masks.push(mask);
            }
        }
        if triples < self.min_triples {
            self.min_triples = triples;
            self.min_witness = mask;
        }
        if triples > self.max_triples {
            self.max_triples = triples;
            self.max_witness = mask;
        }
    }
}

struct Search<'a> {
    n: usize,
    shorter: &'a [Extremizers],
    alpha: &'a [u8],
    // Each entry records an earlier pair completing a triple at x, and its fourth term.
    pairs: Vec<Vec<(Mask, Mask)>>,
    result: Extremizers,
}

impl<'a> Search<'a> {
    fn new(n: usize, shorter: &'a [Extremizers], alpha: &'a [u8]) -> Self {
        let pairs = (0..n)
            .map(|x| {
                (1..=x / 2)
                    .map(|d| {
                        let pair = (1 << (x - d)) | (1 << (x - 2 * d));
                        let fourth = if x + d < n { 1 << (x + d) } else { 0 };
                        (pair, fourth)
                    })
                    .collect()
            })
            .collect();
        Self {
            n,
            shorter,
            alpha,
            pairs,
            result: Extremizers {
                size: shorter[n - 1].size,
                ..Extremizers::default()
            },
        }
    }

    /// Bound the number of future choices by splitting into disjoint small intervals.
    /// Fixed selected points in the first window use up part of its capacity.
    fn window_bound(&self, selected: Mask, available: Mask, start: usize) -> u32 {
        let mut masks = (selected | available) >> start;
        let mut capacity = 0;
        while masks != 0 {
            let window = (masks & low_mask(WINDOW)) as usize;
            capacity += u32::from(self.alpha[window]);
            masks >>= WINDOW;
        }
        capacity - (selected >> start).count_ones()
    }

    fn visit(&mut self, selected: Mask, available: Mask, size: u32, triples: u32) {
        if available == 0 {
            self.result.record(selected, size, triples);
            return;
        }
        let needed = self.result.size.saturating_sub(size);
        if available.count_ones() < needed {
            return;
        }
        let x = available.trailing_zeros() as usize;
        let end = MASK_BITS - available.leading_zeros() as usize;
        let span = end - x;
        if span < self.n && self.shorter[span].size < needed {
            return;
        }
        if self.window_bound(selected, available, x) < needed
            || self.window_bound(selected, available, x.saturating_sub(WINDOW / 2)) < needed
        {
            return;
        }

        // If the suffix must itself be a maximizer, its complete short-interval
        // catalogue gives every possible completion. Larger catalogues use the usual recursion.
        if span < self.n && self.shorter[span].size == needed {
            if let Some(masks) = &self.shorter[span].catalogue {
                for &suffix in masks {
                    let shifted = suffix << x;
                    if shifted & !available != 0 {
                        continue;
                    }
                    let full = selected | shifted;
                    if let Some(total_triples) = count_if_four_free(full, end) {
                        self.result.record(full, size + needed, total_triples);
                    }
                }
                return;
            }
        }

        let bit = Mask::from(1u8) << x;
        let remaining = available ^ bit;
        let mut forbidden = 0;
        let mut added_triples = 0;
        for &(pair, fourth) in &self.pairs[x] {
            if selected & pair == pair {
                forbidden |= fourth;
                added_triples += 1;
            }
        }
        self.visit(
            selected | bit,
            remaining & !forbidden,
            size + 1,
            triples + added_triples,
        );
        self.visit(selected, remaining, size, triples);
    }
}

fn count_if_four_free(mask: Mask, end: usize) -> Option<u32> {
    let mut triples = 0;
    for d in 1..=(end - 1) / 2 {
        let starts = mask & (mask >> d) & (mask >> (2 * d));
        if 3 * d < end && starts & (mask >> (3 * d)) != 0 {
            return None;
        }
        triples += starts.count_ones();
    }
    Some(triples)
}

fn main() -> Result<(), Box<dyn Error>> {
    let limit: usize = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "40".into())
        .parse()?;
    if !(1..=MASK_BITS).contains(&limit) {
        return Err("choose an upper endpoint from 1 through 128".into());
    }
    let alpha = window_bounds();
    let mut shorter = vec![Extremizers::default()];
    println!("n r4 maximizers min_triples max_triples min_mask_hex max_mask_hex");
    for n in 1..=limit {
        let mut search = Search::new(n, &shorter, &alpha);
        search.visit(0, low_mask(n), 0, 0);
        let r = search.result;
        assert!(r.count > 0);
        println!(
            "{} {} {} {} {} {:x} {:x}",
            n, r.size, r.count, r.min_triples, r.max_triples, r.min_witness, r.max_witness
        );
        shorter.push(r);
    }
    Ok(())
}

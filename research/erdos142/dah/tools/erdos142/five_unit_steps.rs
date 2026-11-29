//! Exact finite-state certificate for length-five progressions of steps 1, 3 and 5.

const HISTORY: usize = 20;
const STATES: usize = 1 << HISTORY;
const IMPOSSIBLE: i16 = i16::MIN;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    score: i16,
    count: u8,
}

const EMPTY: Entry = Entry { score: IMPOSSIBLE, count: 0 };

fn combine(left: Entry, right: Entry) -> Entry {
    if left.score > right.score {
        left
    } else if right.score > left.score {
        right
    } else {
        Entry { score: left.score, count: (left.count + right.count).min(2) }
    }
}

fn advance(entry: Entry, gain: i16) -> Entry {
    if entry.count == 0 {
        EMPTY
    } else {
        Entry { score: entry.score + gain, ..entry }
    }
}

fn main() {
    let masks: Vec<usize> = [1, 3, 5].iter()
        .map(|d| (1..=4).fold(0, |m, j| m | (1 << (j*d-1))))
        .collect();
    let allowed: Vec<bool> = (0..STATES)
        .map(|s| masks.iter().all(|&mask| s & mask != mask))
        .collect();
    let mut best = vec![EMPTY; STATES];
    let mut next = best.clone();
    let mut at_61 = Vec::new();
    best[0] = Entry { score: 0, count: 1 };

    for n in 1..=65 {
        for low in 0..STATES/2 {
            let high = low + STATES/2;
            next[2*low] = advance(combine(best[low], best[high]), -3);
            let a = if allowed[low] { best[low] } else { EMPTY };
            let b = if allowed[high] { best[high] } else { EMPTY };
            next[2*low+1] = advance(combine(a, b), 1);
        }
        std::mem::swap(&mut next, &mut best);
        let maximum = best.iter().copied().fold(EMPTY, combine);
        if n <= 20 {
            let expected = n - n/5;
            assert_eq!(maximum.score, (4*expected - 3*n) as i16);
        } else if n == 21 {
            assert_eq!(maximum.score, 1);
        } else {
            let scores = [4, 5, 2, 3];
            assert_eq!(maximum.score, scores[n%4]);
            if n%4 == 1 {
                assert_eq!(maximum.count, 1);
            }
        }
        if n == 61 {
            at_61 = best.clone();
        }
    }
    assert_eq!(at_61, best);
    println!("All {STATES} scores and clipped counts agree at 61 and 65.");
}

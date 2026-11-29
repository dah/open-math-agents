//! Exhaustive check of the three candidate midpoint-graph classes modulo 91.
//! Visit every one- and two-exchange support directly, without pruning.

use std::collections::HashMap;

const Q: usize = 91;
const M: usize = 2 * Q;
const REPS: [[usize; 28]; 3] = [
    [
        0, 1, 10, 11, 13, 17, 18, 22, 23, 26, 27, 29, 30, 32, 38, 39, 40, 46, 48, 49, 51, 55, 56,
        60, 61, 67, 68, 77,
    ],
    [
        0, 9, 10, 12, 16, 17, 21, 22, 25, 26, 28, 29, 31, 37, 38, 39, 45, 47, 48, 50, 51, 54, 55,
        59, 60, 66, 67, 76,
    ],
    [
        0, 1, 10, 11, 17, 18, 22, 23, 27, 29, 30, 32, 38, 39, 40, 46, 48, 49, 51, 52, 55, 56, 60,
        61, 65, 67, 68, 77,
    ],
];
const SEED: [usize; 28] = [
    1, 3, 26, 29, 34, 40, 45, 48, 59, 71, 75, 81, 85, 86, 90, 96, 100, 112, 118, 123, 126, 137,
    142, 145, 157, 168, 173, 180,
];

fn bit(i: usize) -> u128 {
    1 << i
}

fn members(mut mask: u128) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let x = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(x)
    })
}

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn mask_of(points: impl Iterator<Item = usize>) -> u128 {
    points.fold(0, |mask, x| mask | bit(x))
}

/// From each endpoint x, run through every possible midpoint y and look up z=2y-x.
fn coloring(support: u128) -> Option<([i8; Q], usize)> {
    let mut color = [0; Q];
    let mut components = 0;
    for root in members(support) {
        if color[root] != 0 {
            continue;
        }
        components += 1;
        color[root] = 1;
        let mut pending = bit(root);
        while pending != 0 {
            let x = pending.trailing_zeros() as usize;
            pending &= pending - 1;
            for y in members(support) {
                if x == y {
                    continue;
                }
                let z = (2 * y + Q - x) % Q;
                if support & bit(z) == 0 {
                    continue;
                }
                if color[z] == color[x] {
                    return None;
                }
                if color[z] == 0 {
                    color[z] = -color[x];
                    pending |= bit(z);
                }
            }
        }
    }
    Some((color, components))
}

/// Every possible cut starts at a chosen point after translating the digits.
/// For each resulting integer alphabet, also check all smaller positive moduli.
fn best_window_and_modulus(digits: &[usize]) -> (usize, usize) {
    let mut min_width = M;
    let mut min_modulus = M;
    for u in (1..M).filter(|u| gcd(*u, M) == 1) {
        let scaled: Vec<_> = digits.iter().map(|x| u * x % M).collect();
        for &start in &scaled {
            let window: Vec<_> = scaled.iter().map(|x| (x + M - start) % M).collect();
            min_width = min_width.min(1 + window.iter().max().unwrap());
            let mut forbidden_difference = [false; 2 * M];
            for (i, &a) in window.iter().enumerate() {
                for &c in &window[i..] {
                    for &b in &window {
                        if a != b || b != c {
                            forbidden_difference[(a + c).abs_diff(2 * b)] = true;
                        }
                    }
                }
            }
            assert!(!(0..2 * M).step_by(M).any(|d| forbidden_difference[d]));
            if let Some(m) = (digits.len()..min_modulus)
                .find(|m| !(0..2 * M).step_by(*m).any(|d| forbidden_difference[d]))
            {
                min_modulus = m;
            }
        }
    }
    (min_width, min_modulus)
}

fn main() {
    let mut classes = HashMap::new();
    for (class, rep) in REPS.iter().enumerate() {
        for u in (1..Q).filter(|u| gcd(*u, Q) == 1) {
            for t in 0..Q {
                let image = mask_of(rep.iter().map(|x| (u * x + t) % Q));
                if let Some(old) = classes.insert(image, class) {
                    assert_eq!(old, class);
                }
            }
        }
    }
    assert_eq!(classes[&mask_of(SEED.iter().map(|x| x % Q))], 0);
    for (class, rep) in REPS.iter().enumerate() {
        let start = mask_of(rep.iter().copied());
        let outside: Vec<_> = (0..Q).filter(|x| start & bit(*x) == 0).collect();
        let (color, components) = coloring(start).unwrap();
        assert_eq!(components, 1);
        let digits: Vec<_> = rep
            .iter()
            .map(|&x| {
                if x % 2 == usize::from(color[x] > 0) {
                    x
                } else {
                    x + Q
                }
            })
            .collect();
        let (width, modulus) = best_window_and_modulus(&digits);
        let extensions = outside
            .iter()
            .filter(|&&x| coloring(start | bit(x)).is_some())
            .count();
        let mut visits = [0; 2];
        let mut transitions = [[0; 3]; 2];
        let mut visit = |support: u128, layer: usize| {
            visits[layer] += 1;
            if coloring(support).is_some() {
                let dest = *classes
                    .get(&support)
                    .expect("reachable support outside the three classes");
                transitions[layer][dest] += 1;
            }
        };
        for (i, &a) in rep.iter().enumerate() {
            for &x in &outside {
                visit((start ^ bit(a)) | bit(x), 0);
            }
            for &b in &rep[i + 1..] {
                let core = start ^ bit(a) ^ bit(b);
                for (j, &x) in outside.iter().enumerate() {
                    for &y in &outside[j + 1..] {
                        visit(core | bit(x) | bit(y), 1);
                    }
                }
            }
        }
        assert_eq!(visits, [1764, 738234]);
        println!("class {class}: visits {visits:?}, transitions {transitions:?}, extensions {extensions}, width {width}, minimum reusable modulus {modulus}");
    }
}

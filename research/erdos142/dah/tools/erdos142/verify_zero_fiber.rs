//! Check every high-coordinate pair directly, independently of the digit construction.
use std::io::{self, Read};

fn support(values: &[usize]) -> Vec<bool> {
    let mut seen = vec![false; values.iter().max().unwrap() + 1];
    for &x in values {
        assert!(!seen[x]);
        seen[x] = true;
    }
    seen
}

fn ordinary(values: &[usize]) {
    let seen = support(values);
    for (i, &x) in values.iter().enumerate() {
        for &y in &values[i + 1..] {
            if 2 * y - x >= seen.len() {
                break;
            }
            assert!(!seen[2 * y - x]);
        }
    }
}

fn main() {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut lists: Vec<Vec<usize>> = input.lines().map(|line| {
        let mut values: Vec<usize> = line.split_whitespace().map(|s| s.parse().unwrap()).collect();
        values.sort_unstable();
        values
    }).collect();
    assert_eq!(lists.len(), 3);
    let extra = lists.pop().unwrap();
    let digits = lists.pop().unwrap();
    let high = lists.pop().unwrap();
    ordinary(&high);
    ordinary(&extra);

    let m = 275;
    let mut residues = support(&digits);
    assert!(residues.len() <= m);
    residues.resize(m, false);
    assert!(!residues[0]);
    residues[0] = true;
    // With a nonzero midpoint the only allowed modular progressions are constant.
    for &y in &digits {
        for x in 0..m {
            if x != y && residues[x] {
                assert!(!residues[(2 * y + m - x) % m]);
            }
        }
    }
    let mut forbidden_sums = vec![false; 2 * high.last().unwrap() + 1];
    for (i, &x) in high.iter().enumerate() {
        for &y in &high[i..] {
            forbidden_sums[x + y] = true;
        }
    }
    for &z in &extra {
        assert!(z == 0 || !forbidden_sums.get(2 * z - 1).copied().unwrap_or(false));
    }
    let count = high.len() * digits.len() + extra.len();
    let largest = 1 + (m * high.last().unwrap() + digits.last().unwrap()).max(m * extra.last().unwrap());
    assert_eq!((count, largest), (556564, 400379101));
    println!("Verified {count} distinct progression-free points with largest positive coordinate {largest}.");
}

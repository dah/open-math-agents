//! Exact search using three exposed points and the graph of forbidden reflections.

use std::env;

type Mask = u64;

fn bit(point: usize) -> Mask {
    1 << point
}

fn take_first(mask: &mut Mask) -> usize {
    let point = mask.trailing_zeros() as usize;
    *mask &= *mask - 1;
    point
}

struct Grid {
    prime: usize,
    size: usize,
    reflection: Vec<Vec<usize>>,
    nodes: u64,
    candidates: u64,
}

impl Grid {
    fn new(prime: usize) -> Self {
        let size = prime * prime;
        let mut reflection = vec![vec![0; size]; size];
        for (center, row) in reflection.iter_mut().enumerate() {
            for (point, opposite) in row.iter_mut().enumerate() {
                let x = (2 * (center % prime) + prime - point % prime) % prime;
                let y = (2 * (center / prime) + prime - point / prime) % prime;
                *opposite = y * prime + x;
            }
        }
        Self {
            prime,
            size,
            reflection,
            nodes: 0,
            candidates: 0,
        }
    }

    fn contains_no_balanced_subset(&self, mut points: Mask) -> bool {
        while points != 0 {
            let mut centers = points;
            let mut exposed = None;
            while centers != 0 {
                let center = take_first(&mut centers);
                let mut endpoints = points & !bit(center);
                let mut paired = false;
                while endpoints != 0 {
                    let point = take_first(&mut endpoints);
                    if points & bit(self.reflection[center][point]) != 0 {
                        paired = true;
                        break;
                    }
                }
                if !paired {
                    exposed = Some(center);
                    break;
                }
            }
            match exposed {
                Some(center) => points &= !bit(center),
                None => return false,
            }
        }
        true
    }

    fn extend(
        &mut self,
        mut available: Mask,
        selected: Mask,
        need: usize,
        conflict: &[Mask],
    ) -> Option<Mask> {
        self.nodes += 1;
        if need == 0 {
            self.candidates += 1;
            return self
                .contains_no_balanced_subset(selected)
                .then_some(selected);
        }
        if (available.count_ones() as usize) < need {
            return None;
        }

        // At most one point of any pairwise conflicting group can be selected.
        let mut order = [0; 64];
        let mut group_number = [0; 64];
        let mut used = 0;
        let mut ungrouped = available;
        let mut groups = 0;
        while ungrouped != 0 {
            groups += 1;
            let mut compatible_with_group = ungrouped;
            while compatible_with_group != 0 {
                let point = take_first(&mut compatible_with_group);
                ungrouped &= !bit(point);
                compatible_with_group &= conflict[point];
                order[used] = point;
                group_number[used] = groups;
                used += 1;
            }
        }
        for i in (0..used).rev() {
            if group_number[i] < need {
                break;
            }
            let point = order[i];
            available &= !bit(point);
            if let Some(witness) = self.extend(
                available & !conflict[point],
                selected | bit(point),
                need - 1,
                conflict,
            ) {
                return Some(witness);
            }
        }
        None
    }

    fn with_prefix(&mut self, prefix: &[usize], target: usize) -> Option<Mask> {
        let chosen = prefix.iter().fold(0, |mask, &point| mask | bit(point));
        let mut available = (bit(self.size) - 1) & !chosen;
        let mut conflict = vec![0; self.size];
        for (i, &center) in prefix.iter().enumerate() {
            let mut later_points = 0;
            for &point in &prefix[i + 1..] {
                let opposite = self.reflection[center][point];
                if later_points & bit(opposite) != 0 {
                    return None;
                }
                later_points |= bit(point);
                available &= !bit(opposite);
            }
            for (point, neighbors) in conflict.iter_mut().enumerate() {
                *neighbors |= bit(self.reflection[center][point]);
            }
        }
        self.extend(available, chosen, target - prefix.len(), &conflict)
    }

    fn search(&mut self, target: usize) -> Option<Mask> {
        // An affine map puts the first two removed points at (0,0), (1,0).
        // An off-axis third point can then be sent to (0,1).
        for third in (2..self.prime).chain(std::iter::once(self.prime)) {
            if let Some(witness) = self.with_prefix(&[0, 1, third], target) {
                return Some(witness);
            }
        }
        None
    }
}

fn main() {
    let arguments: Vec<_> = env::args().skip(1).collect();
    assert_eq!(arguments.len(), 2, "usage: verify_balanced_grid PRIME SIZE");
    let prime = arguments[0].parse().expect("integer prime required");
    assert!([3, 5, 7].contains(&prime), "supported primes are 3, 5, 7");
    let target = arguments[1].parse().expect("integer size required");
    assert!(
        (3..=prime * prime).contains(&target),
        "size is outside the grid"
    );
    let mut grid = Grid::new(prime);
    let result = grid.search(target);
    println!(
        "{prime} by {prime}, size {target}, {} search nodes, {} candidates",
        grid.nodes, grid.candidates
    );
    if let Some(mut witness) = result {
        let mut points = Vec::new();
        while witness != 0 {
            let point = take_first(&mut witness);
            points.push((point % prime, point / prime));
        }
        println!("Witness: {points:?}");
    } else {
        println!("Every candidate contains a nonempty balanced subset.");
    }
}

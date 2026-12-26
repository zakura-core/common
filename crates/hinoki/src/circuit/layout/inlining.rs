//! Substitute a uniquely determined private cell in all of its remaining gates.

use alloc::{vec, vec::Vec};

use super::{Atom, BTreeSet, Cell, Expr, Field, Fp, Layout, PrimeField};

const MAX_DEGREE: usize = 6;
const MAX_TERMS: usize = 64;
const MAX_USERS: usize = 20;

impl Expr {
    // Collect signed summands of a gate, stopping at each product. Only
    // standalone advice terms with constant nonzero coefficients can be solved directly.
    fn linear_candidates(&self, weight: Fp, out: &mut Vec<(Cell, Fp)>) {
        match self {
            Self::Atom(Atom::Cell(c)) if weight != Fp::ZERO => out.push((*c, weight)),
            Self::Add(a, b) => {
                a.linear_candidates(weight, out);
                b.linear_candidates(weight, out);
            }
            Self::Neg(a) => a.linear_candidates(-weight, out),
            Self::Scale(k, a) => a.linear_candidates(*k * weight, out),
            _ => {}
        }
    }

    fn substituted(&self, needle: Cell, replacement: &Self) -> Self {
        match self {
            Self::Atom(Atom::Cell(c)) if *c == needle => replacement.clone(),
            Self::Atom(x) => Self::Atom(*x),
            Self::Neg(a) => Self::neg(a.substituted(needle, replacement)),
            Self::Scale(k, a) => Self::scale(a.substituted(needle, replacement), *k),
            Self::Add(a, b) => Self::add(
                a.substituted(needle, replacement),
                b.substituted(needle, replacement),
            ),
            Self::Mul(a, b) => Self::mul(
                a.substituted(needle, replacement),
                b.substituted(needle, replacement),
            ),
        }
    }

    fn used_in_product(&self, cell: Cell) -> bool {
        match self {
            Self::Atom(_) => false,
            Self::Neg(a) | Self::Scale(_, a) => a.used_in_product(cell),
            Self::Add(a, b) => a.used_in_product(cell) || b.used_in_product(cell),
            Self::Mul(_, _) => {
                let mut found = false;
                self.visit_cells(&mut |c| found |= c == cell);
                found
            }
        }
    }

    fn cost(&self) -> (usize, usize) {
        match self {
            Self::Atom(Atom::Const(_)) => (0, 1),
            Self::Atom(_) => (1, 1),
            Self::Neg(a) | Self::Scale(_, a) => a.cost(),
            Self::Add(a, b) => {
                let (x, n) = a.cost();
                let (y, m) = b.cost();
                (x.max(y), n.saturating_add(m))
            }
            Self::Mul(a, b) => {
                let (x, n) = a.cost();
                let (y, m) = b.cost();
                (x.saturating_add(y), n.saturating_mul(m))
            }
        }
    }
}

// The gates that read each cell. A cell indexes `Layout::widths`.
type Users = Vec<BTreeSet<usize>>;

fn register(users: &mut Users, row: usize, gate: &Expr) {
    gate.visit_cells(&mut |cell| {
        users[cell as usize].insert(row);
    });
}

fn unregister(users: &mut Users, row: usize, gate: &Expr) {
    gate.visit_cells(&mut |cell| {
        users[cell as usize].remove(&row);
    });
}

impl Layout {
    pub(super) fn inline_private_advice(&mut self, reserved: &BTreeSet<Cell>, factored: bool) {
        let mut users: Users = vec![BTreeSet::new(); self.widths.len()];
        for (row, (_, gate)) in self.gates.iter().enumerate() {
            register(&mut users, row, gate);
        }

        let mut removed = vec![false; self.gates.len()];
        for (row, remove) in removed.iter_mut().enumerate() {
            let gate = &self.gates[row].1;
            let mut candidates = Vec::new();
            gate.linear_candidates(Fp::ONE, &mut candidates);
            candidates.retain(|&(cell, _)| {
                (cell as usize) < self.advice_len
                    && self.widths[cell as usize] == Fp::NUM_BITS as u8
                    && !reserved.contains(&cell)
                    && users[cell as usize].len() <= MAX_USERS
            });
            // Preserve expression order on ties so the selected layout is deterministic.
            candidates.sort_by_key(|(cell, _)| users[*cell as usize].len());
            for (cell, coefficient) in candidates {
                let mut occurrences = 0;
                self.gates[row]
                    .1
                    .visit_cells(&mut |other| occurrences += usize::from(cell == other));
                if occurrences != 1 {
                    continue;
                }

                // The defining equation is k*x + p = 0 with k nonzero and x
                // absent from p. Reconstruct x = -p/k in reverse removal order.
                let rest = self.gates[row]
                    .1
                    .substituted(cell, &Expr::constant(Fp::ZERO));
                let value = Expr::scale(rest, -coefficient.invert().unwrap());
                // Without factored gates the compiler materializes each inner
                // product. Keep the shared cell instead of paying for each use.
                let avoid_nesting = !factored && value.cost().0 > 1;
                // Commit the substitution only if every use fits, including
                // uses introduced into earlier rows by previous substitutions.
                let changes: Option<Vec<_>> = users[cell as usize]
                    .iter()
                    .copied()
                    .filter(|&other| other != row)
                    .map(|other| {
                        let gate = &self.gates[other].1;
                        if avoid_nesting && gate.used_in_product(cell) {
                            return None;
                        }
                        let next = gate.substituted(cell, &value);
                        let (degree, terms) = next.cost();
                        (degree <= MAX_DEGREE && terms <= MAX_TERMS).then_some((other, next))
                    })
                    .collect();
                let Some(changes) = changes else { continue };
                unregister(&mut users, row, &self.gates[row].1);
                *remove = true;
                for (other, next) in changes {
                    let gate = &mut self.gates[other].1;
                    unregister(&mut users, other, gate);
                    register(&mut users, other, &next);
                    *gate = next;
                }
                break;
            }
        }
        let mut removed = removed.into_iter();
        self.gates.retain(|_| !removed.next().unwrap());
    }
}

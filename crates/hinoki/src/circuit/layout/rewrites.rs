//! Rewrite a gate of a shape into a gate of a shape.
//!
//! A pass that puts an expression in place of a cell of a gate builds the
//! same tree for every gate of a shape, up to the cells. So what comes of
//! it is kept by what it depends on: the shapes, which of their cells is
//! replaced, and which cells of the two are the same cell. A gate that is
//! rewritten like one before it gets the shape that the first one got,
//! with its own cells, and no tree is built for it.

use alloc::{boxed::Box, collections::BTreeMap, sync::Arc, vec::Vec};

use ff::{Field, PrimeField};

use super::{Atom, Cell, Expr, Fp, Gate, Shape};

/// A table that is only looked up, and so needs no order.
#[cfg(feature = "std")]
pub(super) type Memo<K, V> =
    std::collections::HashMap<K, V, crate::circuit::binary_circuit::FormBuild>;
#[cfg(not(feature = "std"))]
pub(super) type Memo<K, V> = BTreeMap<K, V>;

impl Expr {
    /// Bytes that two expressions have in common only if they are the same
    /// expression.
    fn write_key(&self, key: &mut Vec<u8>) {
        match self {
            Self::Atom(Atom::Const(value)) => {
                key.push(0);
                key.extend_from_slice(value.to_repr().as_ref());
            }
            Self::Atom(Atom::Cell(cell)) => {
                key.push(1);
                key.extend_from_slice(&cell.to_le_bytes());
            }
            Self::Neg(value) => {
                key.push(2);
                value.write_key(key);
            }
            Self::Scale(factor, value) => {
                key.push(3);
                key.extend_from_slice(factor.to_repr().as_ref());
                value.write_key(key);
            }
            Self::Add(left, right) => {
                key.push(4);
                left.write_key(key);
                right.write_key(key);
            }
            Self::Mul(left, right) => {
                key.push(5);
                left.write_key(key);
                right.write_key(key);
            }
        }
    }
}

/// A shape, and where each of its cells comes from: its number among the
/// cells that the rewrite was given.
#[derive(Clone)]
pub(super) struct Rewritten {
    pub(super) shape: Arc<Shape>,
    pub(super) from: Box<[Cell]>,
}

impl Rewritten {
    /// The gate, for the cells that the rewrite was given.
    pub(super) fn gate(&self, cells: &[Cell]) -> Gate {
        let cells = self.from.iter().map(|&number| cells[number as usize]);
        Gate::Shaped(self.shape.clone(), cells.collect())
    }
}

/// The address of a shape, which stands for the shape while it is held.
pub(super) fn address(shape: &Arc<Shape>) -> usize {
    Arc::as_ptr(shape) as usize
}

/// The rewrites made so far.
#[derive(Default)]
pub(super) struct Rewrites {
    /// The shapes that the rewrites gave, by their expressions. Rewrites
    /// that come to the same expression share its shape, so that a later
    /// rewrite of either is found again, and so is all that a later pass
    /// keeps by shape.
    shapes: Memo<Vec<u8>, Arc<Shape>>,
    /// Every shape whose address is in a key. An address stands for its
    /// shape only while the shape is alive.
    held: Vec<Arc<Shape>>,
    /// A shape with definitions in place of some of its cells, by the
    /// address of the shape and what [`Self::defined`] says of the rest.
    defined: Memo<(usize, Box<[Cell]>), Rewritten>,
}

impl Rewrites {
    /// Keep `shape` alive, since a key has its address.
    pub(super) fn hold(&mut self, shape: &Arc<Shape>) {
        self.held.push(shape.clone());
    }

    /// The shape of `expr`, which is over numbers of cells, and the number
    /// that each cell of the shape was in `expr`.
    pub(super) fn shape_of(&mut self, expr: Expr) -> Rewritten {
        let (shape, from) = Shape::of(expr);
        let mut key = Vec::new();
        shape.expr.write_key(&mut key);
        let shape = self.shapes.entry(key).or_insert_with(|| Arc::new(shape));
        Rewritten {
            shape: shape.clone(),
            from: from.into(),
        }
    }

    /// Give a gate with an expression of its own the shape of it.
    pub(super) fn shape(&mut self, gate: &mut Gate) {
        if let Gate::Owned(expr) = gate {
            let expr = core::mem::replace(expr, Expr::constant(Fp::ZERO));
            let (shape, cells) = Shape::of(expr);
            let mut key = Vec::new();
            shape.expr.write_key(&mut key);
            let shape = self.shapes.entry(key).or_insert_with(|| Arc::new(shape));
            *gate = Gate::Shaped(shape.clone(), cells.into());
        }
    }

    /// [`Gate::substitute_linear`] of a gate of a shape, which reads a cell
    /// that has a definition. `weights` has a number for the weights of
    /// each definition, the same for two only if their weights are.
    pub(super) fn defined(
        &mut self,
        shape: &Arc<Shape>,
        cells: &[Cell],
        definitions: &BTreeMap<Cell, Vec<(Cell, Fp)>>,
        weights: &super::CellMap<Cell>,
        defined: &[bool],
    ) -> Gate {
        // The cells of the gate, and after them the cells of the
        // definitions that are not among those before them.
        let mut all = cells.to_vec();
        // For each cell with a definition: its number, the number of its
        // weights, and the number of each cell of the definition in `all`.
        let mut key = Vec::new();
        for (number, cell) in cells.iter().enumerate() {
            if !defined.get(*cell as usize).copied().unwrap_or(false) {
                continue;
            }
            let Some(terms) = definitions.get(cell) else {
                continue;
            };
            key.push(number as Cell);
            key.push(weights[cell]);
            for (term, _) in terms {
                let known = all.iter().position(|other| other == term);
                let at = known.unwrap_or_else(|| {
                    all.push(*term);
                    all.len() - 1
                });
                key.push(at as Cell);
            }
        }
        let key = (address(shape), key.into_boxed_slice());
        if let Some(known) = self.defined.get(&key) {
            return known.gate(&all);
        }
        // Build it over the numbers of the cells in `all`.
        let numbered: BTreeMap<Cell, Vec<(Cell, Fp)>> = (cells.iter().enumerate())
            .filter(|(_, cell)| defined.get(**cell as usize).copied().unwrap_or(false))
            .filter_map(|(number, cell)| {
                let terms = (definitions.get(cell)?.iter())
                    .map(|(term, weight)| {
                        let at = all.iter().position(|other| other == term);
                        (at.expect("entered above") as Cell, *weight)
                    })
                    .collect();
                Some((number as Cell, terms))
            })
            .collect();
        let mut has = alloc::vec![false; cells.len()];
        for &number in numbered.keys() {
            has[number as usize] = true;
        }
        let mut expr = shape.expr.clone();
        expr.substitute_linear(&numbered, &has);
        let rewritten = self.shape_of(expr);
        self.hold(shape);
        let gate = rewritten.gate(&all);
        self.defined.insert(key, rewritten);
        gate
    }
}

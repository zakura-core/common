//! Specialize Halo 2 gates on the full domain and lookups on the usable rows.
//! Resolve each copy cycle to a wire, including its fixed and instance endpoints.

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
    vec::Vec,
};

use ff::{Field, PrimeField};
#[cfg(feature = "std")]
use halo2_proofs::plonk::{Any, Expression, backend::Assembled};
use pasta_curves::pallas::Base as Fp;

/// A table that is only looked up by cell, and so needs no order.
#[cfg(feature = "std")]
type CellMap<V> = std::collections::HashMap<Cell, V, crate::circuit::binary_circuit::FormBuild>;
#[cfg(not(feature = "std"))]
type CellMap<V> = BTreeMap<Cell, V>;

use crate::{InstanceShape, multicore::prelude::*};

pub(crate) mod cells;
mod inlining;
mod rewrites;

pub type Cell = u32;
/// A fixture cell's advice column and row.
pub type CellAddress = (usize, usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Atom {
    Const(Fp),
    Cell(Cell),
}

/// The cells of an affine form with the weight of each, in the order of the
/// cells. A form has few cells, so a sorted vector serves better than a
/// tree with a node for each.
#[derive(Default)]
struct Terms(Vec<(Cell, Fp)>);

impl Terms {
    /// Add `weight` to the weight of `cell`. The cell stays in the form if
    /// its weight comes to zero.
    fn add(&mut self, cell: Cell, weight: Fp) {
        match self.0.binary_search_by_key(&cell, |&(cell, _)| cell) {
            Ok(at) => self.0[at].1 += weight,
            Err(at) => self.0.insert(at, (cell, weight)),
        }
    }

    fn without_zeros(mut self) -> Vec<(Cell, Fp)> {
        self.0.retain(|&(_, weight)| weight != Fp::ZERO);
        self.0
    }
}

#[derive(Clone, Debug)]
pub enum Expr {
    Atom(Atom),
    Neg(Box<Self>),
    Add(Box<Self>, Box<Self>),
    Mul(Box<Self>, Box<Self>),
    Scale(Fp, Box<Self>),
}

impl Expr {
    fn constant(value: Fp) -> Self {
        Self::Atom(Atom::Const(value))
    }

    fn neg(value: Self) -> Self {
        match value {
            Self::Atom(Atom::Const(value)) => Self::constant(-value),
            Self::Neg(inner) => *inner,
            value => Self::Neg(Box::new(value)),
        }
    }

    fn scale(value: Self, factor: Fp) -> Self {
        if factor == Fp::ZERO {
            return Self::constant(Fp::ZERO);
        }
        if factor == Fp::ONE {
            return value;
        }
        if factor == -Fp::ONE {
            return Self::neg(value);
        }
        match value {
            Self::Atom(Atom::Const(value)) => Self::constant(value * factor),
            Self::Scale(current, inner) => Self::scale(*inner, current * factor),
            value => Self::Scale(factor, Box::new(value)),
        }
    }

    fn add(a: Self, b: Self) -> Self {
        match (a, b) {
            (Self::Atom(Atom::Const(a)), Self::Atom(Atom::Const(b))) => Self::constant(a + b),
            (Self::Atom(Atom::Const(c)), value) | (value, Self::Atom(Atom::Const(c)))
                if c == Fp::ZERO =>
            {
                value
            }
            (a, b) => Self::Add(Box::new(a), Box::new(b)),
        }
    }

    fn mul(a: Self, b: Self) -> Self {
        match (a, b) {
            (Self::Atom(Atom::Const(c)), value) | (value, Self::Atom(Atom::Const(c))) => {
                Self::scale(value, c)
            }
            (a, b) => Self::Mul(Box::new(a), Box::new(b)),
        }
    }

    fn constant_value(&self) -> Option<Fp> {
        match *self {
            Self::Atom(Atom::Const(value)) => Some(value),
            _ => None,
        }
    }

    pub(crate) fn atom(&self) -> Option<Atom> {
        match *self {
            Self::Atom(atom) => Some(atom),
            _ => None,
        }
    }

    fn affine(&self, scale: Fp, constant: &mut Fp, terms: &mut Terms) -> Option<()> {
        match self {
            Self::Atom(Atom::Const(c)) => *constant += scale * c,
            Self::Atom(Atom::Cell(cell)) => terms.add(*cell, scale),
            Self::Neg(inner) => inner.affine(-scale, constant, terms)?,
            Self::Scale(c, inner) => inner.affine(scale * c, constant, terms)?,
            Self::Add(a, b) => {
                a.affine(scale, constant, terms)?;
                b.affine(scale, constant, terms)?;
            }
            Self::Mul(..) => return None,
        }
        Some(())
    }

    /// Mark each cell that the expression reads inside a product. `inside`
    /// says whether the expression is itself inside one.
    fn mark_products(&self, inside: bool, marks: &mut [bool]) {
        match self {
            Self::Atom(Atom::Cell(cell)) => marks[*cell as usize] |= inside,
            Self::Atom(Atom::Const(_)) => {}
            Self::Neg(value) | Self::Scale(_, value) => value.mark_products(inside, marks),
            Self::Add(left, right) => {
                left.mark_products(inside, marks);
                right.mark_products(inside, marks);
            }
            Self::Mul(left, right) => {
                left.mark_products(true, marks);
                right.mark_products(true, marks);
            }
        }
    }

    fn visit_cells(&self, visit: &mut impl FnMut(Cell)) {
        match self {
            Self::Atom(Atom::Cell(cell)) => visit(*cell),
            Self::Atom(Atom::Const(_)) => {}
            Self::Neg(value) | Self::Scale(_, value) => value.visit_cells(visit),
            Self::Add(left, right) | Self::Mul(left, right) => {
                left.visit_cells(visit);
                right.visit_cells(visit);
            }
        }
    }

    /// Replace each cell that has a definition by its definition. `defined`
    /// says which cells have one: nearly all cells have none, and a table
    /// answers for those without a search of the definitions.
    fn substitute_linear(
        &mut self,
        definitions: &BTreeMap<Cell, Vec<(Cell, Fp)>>,
        defined: &cells::Flags,
    ) {
        match self {
            Self::Atom(Atom::Cell(cell)) => {
                if defined.get(*cell as usize)
                    && let Some(terms) = definitions.get(cell)
                {
                    *self = terms
                        .iter()
                        .fold(Self::constant(Fp::ZERO), |sum, &(term, weight)| {
                            Self::add(sum, Self::scale(Self::Atom(Atom::Cell(term)), weight))
                        });
                }
            }
            Self::Atom(Atom::Const(_)) => {}
            Self::Neg(value) | Self::Scale(_, value) => {
                value.substitute_linear(definitions, defined);
            }
            Self::Add(left, right) | Self::Mul(left, right) => {
                left.substitute_linear(definitions, defined);
                right.substitute_linear(definitions, defined);
            }
        }
    }

    /// The affine form of an expression that names one cell: its constant
    /// and the cell with its weight, as [`Self::affine`] would collect them.
    /// `None` for a product, as there, and also as soon as a second cell
    /// appears. Most gates are sums of many cells, and a range check asks
    /// this of every one, so it stops early and allocates nothing.
    fn one_cell(&self, scale: Fp, constant: &mut Fp, term: &mut Option<(Cell, Fp)>) -> Option<()> {
        match self {
            Self::Atom(Atom::Const(c)) => *constant += scale * c,
            Self::Atom(Atom::Cell(cell)) => match term {
                Some((other, weight)) if other == cell => *weight += scale,
                Some(_) => return None,
                None => *term = Some((*cell, scale)),
            },
            Self::Neg(inner) => inner.one_cell(-scale, constant, term)?,
            Self::Scale(c, inner) => inner.one_cell(scale * c, constant, term)?,
            Self::Add(a, b) => {
                a.one_cell(scale, constant, term)?;
                b.one_cell(scale, constant, term)?;
            }
            Self::Mul(..) => return None,
        }
        Some(())
    }

    fn range_factors(&self, limits: &mut Option<(Cell, u16)>) -> Option<()> {
        match self {
            Self::Mul(a, b) => {
                a.range_factors(limits)?;
                b.range_factors(limits)?;
            }
            Self::Neg(inner) | Self::Scale(_, inner) => inner.range_factors(limits)?,
            factor => {
                let mut constant = Fp::ZERO;
                let mut term = None;
                factor.one_cell(Fp::ONE, &mut constant, &mut term)?;
                let (cell, coef) = term?;
                let root = if coef == Fp::ONE {
                    -constant
                } else if coef == -Fp::ONE {
                    constant
                } else {
                    return None;
                };
                let root = unsigned_64(root).filter(|root| *root <= 15)?;
                match limits {
                    Some((other, _)) if cell != *other => return None,
                    Some((_, mask)) => *mask |= 1 << root,
                    None => *limits = Some((cell, 1 << root)),
                }
            }
        }
        Some(())
    }

    pub fn range(&self) -> Option<(Cell, u16)> {
        let mut range = None;
        self.range_factors(&mut range)?;
        range
    }

    /// Recognize the running-sum check f*(1-f)=0 after specializing the
    /// selector and the fixed or copied cells.
    pub fn boolean_affine(&self) -> Option<(Fp, Vec<(Cell, Fp)>)> {
        let (a, b) = match self {
            Self::Mul(a, b) => (a, b),
            Self::Neg(expr) | Self::Scale(_, expr) => return expr.boolean_affine(),
            _ => return None,
        };
        let parse = |expr: &Self| {
            let mut constant = Fp::ZERO;
            let mut terms = Terms::default();
            expr.affine(Fp::ONE, &mut constant, &mut terms)?;
            Some((constant, terms.without_zeros()))
        };
        let (constant, terms) = parse(a)?;
        let (other_constant, other_terms) = parse(b)?;
        if constant + other_constant != Fp::ONE
            || terms.len() != other_terms.len()
            || terms
                .iter()
                .zip(&other_terms)
                .any(|((a, c), (b, d))| a != b || *c + *d != Fp::ZERO)
        {
            return None;
        }
        Some((constant, terms))
    }
}

impl Expr {
    /// Put the number of each cell among the distinct cells of the
    /// expression, in the order of their first use, in place of the cell.
    /// `cells` is given empty and returns those cells in that order.
    fn number_cells(&mut self, cells: &mut Vec<Cell>) {
        match self {
            Self::Atom(Atom::Cell(cell)) => {
                let known = cells.iter().position(|other| other == cell);
                let number = known.unwrap_or_else(|| {
                    cells.push(*cell);
                    cells.len() - 1
                });
                *cell = number as Cell;
            }
            Self::Atom(Atom::Const(_)) => {}
            Self::Neg(value) | Self::Scale(_, value) => value.number_cells(cells),
            Self::Add(left, right) | Self::Mul(left, right) => {
                left.number_cells(cells);
                right.number_cells(cells);
            }
        }
    }

    /// The expression with `cells[n]` in place of cell `n`: what
    /// [`Self::number_cells`] was given, if `cells` is what it returned.
    fn with_cells(&self, cells: &[Cell]) -> Self {
        let boxed = |value: &Self| Box::new(value.with_cells(cells));
        match self {
            Self::Atom(Atom::Cell(cell)) => Self::Atom(Atom::Cell(cells[*cell as usize])),
            Self::Atom(atom) => Self::Atom(*atom),
            Self::Neg(value) => Self::Neg(boxed(value)),
            Self::Scale(factor, value) => Self::Scale(*factor, boxed(value)),
            Self::Add(left, right) => Self::Add(boxed(left), boxed(right)),
            Self::Mul(left, right) => Self::Mul(boxed(left), boxed(right)),
        }
    }
}

/// What the gates of one shape have in common.
///
/// A circuit has a gate on many rows, and on most of them it comes to the
/// same expression over other cells. Such gates differ in their cells and
/// in nothing else, so the expression is kept once, with the number of a
/// cell among the distinct cells of a gate, in the order of their first
/// use, where a gate has the cell. Two gates of a shape have the same cell
/// in two places together or not at all.
///
/// What a pass asks of a gate without changing it is mostly the same for
/// every gate of a shape, up to the cells. So it is read here, once.
pub struct Shape {
    expr: Expr,
    /// How many times the expression reads each cell.
    uses: Vec<u32>,
    /// [`Expr::range`] of the expression.
    range: Option<(Cell, u16)>,
    /// [`Expr::boolean_affine`] of the expression.
    boolean: Option<(Fp, Vec<(Cell, Fp)>)>,
    /// What [`Expr::affine`] collects from the expression.
    affine: Option<AffineForm>,
    /// [`small_row`] of `boolean` if there is one, and else of `affine`
    /// if there is one. The weights of a form are those of the shape.
    small: Option<SmallRow>,
    /// [`short_form`] of `affine`, if it has one.
    short: Option<Vec<(Cell, Fp)>>,
}

impl Shape {
    /// The shape of `expr`, and its distinct cells in the order of their
    /// first use.
    fn of(mut expr: Expr) -> (Self, Vec<Cell>) {
        let mut cells = Vec::new();
        expr.number_cells(&mut cells);
        let mut uses = alloc::vec![0; cells.len()];
        expr.visit_cells(&mut |cell| uses[cell as usize] += 1);
        let mut constant = Fp::ZERO;
        let mut terms = Terms::default();
        let affine = expr.affine(Fp::ONE, &mut constant, &mut terms);
        let affine = affine.map(|()| (constant, terms.0));
        let boolean = expr.boolean_affine();
        let form = boolean.as_ref().or(affine.as_ref());
        let short = affine.as_ref();
        let short = short.and_then(|(constant, terms)| short_form(*constant, terms));
        let shape = Self {
            uses,
            range: expr.range(),
            short,
            small: form.and_then(|(constant, terms)| small_row(*constant, terms)),
            boolean,
            affine,
            expr,
        };
        (shape, cells)
    }
}

/// A gate: an expression of its own, or a [`Shape`] with the cells of this
/// gate. A pass that rewrites a gate gives it an expression of its own.
pub enum Gate {
    Owned(Expr),
    Shaped(Arc<Shape>, Box<[Cell]>),
}

impl From<Expr> for Gate {
    fn from(expr: Expr) -> Self {
        Self::Owned(expr)
    }
}

/// The cells of a form of a shape, in the order of the cells as
/// [`Terms`] keeps them. Distinct numbers are distinct cells.
fn form_cells(terms: &[(Cell, Fp)], cells: &[Cell]) -> Vec<(Cell, Fp)> {
    let mut terms: Vec<_> = (terms.iter())
        .map(|&(number, weight)| (cells[number as usize], weight))
        .collect();
    terms.sort_unstable_by_key(|&(cell, _)| cell);
    terms
}

impl Gate {
    /// The expression of the gate.
    pub(crate) fn to_expr(&self) -> Expr {
        match self {
            Self::Owned(expr) => expr.clone(),
            Self::Shaped(shape, cells) => shape.expr.with_cells(cells),
        }
    }

    pub(crate) fn into_expr(self) -> Expr {
        match self {
            Self::Owned(expr) => expr,
            Self::Shaped(shape, cells) => shape.expr.with_cells(&cells),
        }
    }

    /// The expression to walk, and the cells that its cells are numbers
    /// of, if they are.
    pub(crate) fn view(&self) -> (&Expr, Option<&[Cell]>) {
        match self {
            Self::Owned(expr) => (expr, None),
            Self::Shaped(shape, cells) => (&shape.expr, Some(cells)),
        }
    }

    /// The shape of the gate and its cells, if it has one.
    pub(crate) fn shaped(&self) -> Option<(&Arc<Shape>, &[Cell])> {
        match self {
            Self::Owned(_) => None,
            Self::Shaped(shape, cells) => Some((shape, cells)),
        }
    }

    /// Every cell that the gate reads, at least once each. A cell that the
    /// gate reads again may come again.
    fn each_cell(&self, visit: &mut impl FnMut(Cell)) {
        match self {
            Self::Owned(expr) => expr.visit_cells(visit),
            Self::Shaped(_, cells) => cells.iter().copied().for_each(visit),
        }
    }

    /// The cells that the gate reads, with how many times it reads each. A
    /// cell may come in several parts.
    fn uses(&self, count: &mut impl FnMut(Cell, usize)) {
        match self {
            Self::Owned(expr) => expr.visit_cells(&mut |cell| count(cell, 1)),
            Self::Shaped(shape, cells) => {
                for (&cell, &uses) in cells.iter().zip(&shape.uses) {
                    count(cell, uses as usize);
                }
            }
        }
    }

    /// [`Expr::range`] of the gate.
    pub fn range(&self) -> Option<(Cell, u16)> {
        match self {
            Self::Owned(expr) => expr.range(),
            Self::Shaped(shape, cells) => shape
                .range
                .map(|(number, mask)| (cells[number as usize], mask)),
        }
    }

    /// [`Expr::boolean_affine`] of the gate.
    pub fn boolean_affine(&self) -> Option<(Fp, Vec<(Cell, Fp)>)> {
        match self {
            Self::Owned(expr) => expr.boolean_affine(),
            Self::Shaped(shape, cells) => {
                let (constant, terms) = shape.boolean.as_ref()?;
                Some((*constant, form_cells(terms, cells)))
            }
        }
    }

    /// What [`Expr::affine`] collects from the gate.
    fn affine_form(&self) -> Option<AffineForm> {
        match self {
            Self::Owned(expr) => {
                let mut constant = Fp::ZERO;
                let mut terms = Terms::default();
                expr.affine(Fp::ONE, &mut constant, &mut terms)?;
                Some((constant, terms.0))
            }
            Self::Shaped(shape, cells) => {
                let (constant, terms) = shape.affine.as_ref()?;
                Some((*constant, form_cells(terms, cells)))
            }
        }
    }

    /// What [`propagate_narrow_words`] reads from the gate: [`small_row`]
    /// of the form that [`Self::boolean_affine`] or else
    /// [`Self::affine_form`] gives, if the gate has such a form and the
    /// form such a row. The terms of the row are put after those in
    /// `terms`, and its constant is returned with whether the first of the
    /// two gave the form. A gate without a row leaves `terms` as it is.
    ///
    /// The small row of a gate of a shape is that of the shape over the
    /// cells of the gate: its weights are the shape's, and distinct
    /// numbers are distinct cells. So a weight is read once for a shape,
    /// and not once for each gate, and a gate of a shape that has no row
    /// is passed over without reading its cells.
    fn narrow_row(&self, terms: &mut Vec<(Cell, i64)>) -> Option<(i64, bool)> {
        match self {
            Self::Owned(expr) => {
                let (boolean, form) = match expr.boolean_affine() {
                    Some(form) => (true, form),
                    None => (false, self.affine_form()?),
                };
                let (constant, row) = small_row(form.0, &form.1)?;
                terms.extend(row);
                Some((constant, boolean))
            }
            Self::Shaped(shape, cells) => {
                let (constant, row) = shape.small.as_ref()?;
                let start = terms.len();
                let row = row.iter();
                terms.extend(row.map(|&(number, weight)| (cells[number as usize], weight)));
                terms[start..].sort_unstable_by_key(|&(cell, _)| cell);
                Some((*constant, shape.boolean.is_some()))
            }
        }
    }

    /// [`short_form`] of what [`Self::affine_form`] gives, if the gate has
    /// both. Its terms are put after those in `terms`. A gate without one
    /// leaves `terms` as it is, and returns `false`.
    ///
    /// Whether a gate of a shape has one is read from the shape, and so
    /// are its weights: the form of a gate is the form of its shape over
    /// the cells of the gate, and distinct numbers are distinct cells.
    fn short_form(&self, terms: &mut Vec<(Cell, Fp)>) -> bool {
        match self {
            Self::Owned(_) => {
                let short = self.affine_form();
                let short = short.and_then(|(constant, terms)| short_form(constant, &terms));
                let Some(short) = short else {
                    return false;
                };
                terms.extend(short);
            }
            Self::Shaped(shape, cells) => {
                let Some(short) = &shape.short else {
                    return false;
                };
                let start = terms.len();
                let short = short.iter();
                terms.extend(short.map(|&(number, weight)| (cells[number as usize], weight)));
                terms[start..].sort_unstable_by_key(|&(cell, _)| cell);
            }
        }
        true
    }

    /// Whether the gate reads a cell that `defined` has.
    fn reads_any(&self, defined: &cells::Flags) -> bool {
        let mut any = false;
        self.each_cell(&mut |cell| any |= defined.get(cell as usize));
        any
    }
}

pub struct Lookup {
    pub table: Vec<Vec<Fp>>,
    pub key_positions: Vec<usize>,
    pub inputs: Vec<Vec<Expr>>,
}

impl Lookup {
    pub fn column_widths(&self) -> Vec<u8> {
        (0..self.table[0].len())
            .map(|i| self.table.iter().map(|row| bits(row[i])).max().unwrap())
            .collect()
    }
}

/// The constant of an affine gate and its cells with their weights, as
/// [`Expr::affine`] collects them.
type AffineForm = (Fp, Vec<(Cell, Fp)>);

/// A form whose constant and weights are all small, without the terms of
/// no weight, in the order of the form.
type SmallRow = (i64, Vec<(Cell, i64)>);

/// The terms of a form that have a weight, if the form has no constant and
/// at most five such terms: a short homogeneous linear form. The limit
/// keeps a gate that gets one in place of a cell from growing much.
fn short_form(constant: Fp, terms: &[(Cell, Fp)]) -> Option<Vec<(Cell, Fp)>> {
    if constant != Fp::ZERO {
        return None;
    }
    let weighted = terms.iter().filter(|&&(_, weight)| weight != Fp::ZERO);
    let terms: Vec<_> = weighted.copied().collect();
    (terms.len() <= 5).then_some(terms)
}

/// The small row of a form, if its constant and weights are small and it
/// has few terms.
fn small_row(constant: Fp, terms: &[(Cell, Fp)]) -> Option<SmallRow> {
    let constant = small_signed(constant)?;
    let terms = terms
        .iter()
        .filter(|(_, weight)| *weight != Fp::ZERO)
        .map(|&(cell, weight)| small_signed(weight).map(|weight| (cell, weight)))
        .collect::<Option<Vec<_>>>()?;
    (terms.len() <= 16).then_some((constant, terms))
}

pub struct Layout {
    pub gates: Vec<(usize, Gate)>,
    pub lookups: Vec<Lookup>,
    pub widths: cells::Widths,
    /// The public cells that a declared advice width made narrower. Each needs its
    /// slot for the width to hold, whether or not a gate reads it.
    pub narrowed_public: Vec<Cell>,
    pub rows: usize,
    pub active: usize,
    pub advice_len: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Inlining {
    Off,
    Unfactored,
    Factored,
}

impl Layout {
    /// Substitute homogeneous linear definitions of unrestricted private advice.
    /// A removed cell can be reconstructed from retained cells in its defining
    /// equation. Keep lookup and binary bindings in the original form.
    pub(super) fn eliminate_linear_advice(
        &mut self,
        protected: impl Iterator<Item = Cell>,
        inlining: Inlining,
    ) {
        // Every cell of a form is asked whether it is protected, so a
        // table says so.
        let given = protected;
        let mut protected = cells::Flags::new(self.widths.len());
        for cell in given {
            protected.set(cell as usize);
        }
        for lookup in &self.lookups {
            for expr in lookup.inputs.iter().flatten() {
                expr.visit_cells(&mut |cell| {
                    protected.set(cell as usize);
                });
            }
        }

        // The linear pass also protects its dependencies while collecting
        // definitions. They are ordinary cells once those definitions are gone.
        let reserved = (inlining != Inlining::Off).then(|| protected.clone());
        // The gates that are short homogeneous linear forms, in order: for
        // each its place and how many terms it has, and then the terms of
        // all of them. Whether a gate of a shape is one is read from its
        // shape, so the gates are only looked at, and a form is a few
        // cells of its gate.
        let mut forms: Vec<(usize, usize)> = Vec::new();
        let mut terms: Vec<(Cell, Fp)> = Vec::new();
        for (at, (_, gate)) in self.gates.iter().enumerate() {
            let start = terms.len();
            if gate.short_form(&mut terms) {
                forms.push((at, terms.len() - start));
            }
        }

        // How many times the gates read a cell decides which cell of a form
        // is removed. Only the cells of the short forms are ever asked about,
        // so those alone are counted. Every cell of every gate is asked
        // whether it is counted, so a table says so, and another has the
        // counts.
        let mut counted = cells::Flags::new(self.widths.len());
        for &(cell, _) in &terms {
            counted.set(cell as usize);
        }
        let mut uses = cells::Counts::new(self.widths.len());
        for (_, gate) in &self.gates {
            gate.uses(&mut |cell, times| {
                if counted.get(cell as usize) {
                    uses.add(cell as usize, times as u64);
                }
            });
        }
        drop(counted);
        let mut forms = forms.into_iter().peekable();
        let mut at = 0;
        let mut next = 0;

        // Which cells have a definition so far, and the definitions without
        // the inverse of the cell's coefficient. Nothing here depends on the
        // inverses, so they are found together afterwards: one inversion
        // for all of them in place of one each.
        let mut defined = cells::Flags::new(self.advice_len);
        let mut found: Vec<(Cell, Vec<(Cell, Fp)>)> = Vec::new();
        let mut coefficients = Vec::new();
        self.gates.retain(|_| {
            let here = at;
            at += 1;
            let Some((_, len)) = forms.next_if(|&(gate, _)| gate == here) else {
                return true;
            };
            let terms = &terms[next..next + len];
            next += len;
            // Keep every definition directly in terms of retained cells.
            let is_defined = |cell: Cell| defined.get(cell as usize);
            if (terms.iter()).any(|&(cell, _)| is_defined(cell)) {
                return true;
            }
            let Some(cell) = terms
                .iter()
                .map(|&(cell, _)| cell)
                .filter(|&cell| {
                    (cell as usize) < self.advice_len
                        && self.widths.get(cell as usize) == cells::Widths::FULL
                        && !protected.get(cell as usize)
                })
                .min_by_key(|&cell| (uses.get(cell as usize), cell))
            else {
                return true;
            };
            let mut terms = terms.to_vec();
            let at = terms.iter().position(|&(other, _)| other == cell).unwrap();
            coefficients.push(-terms.remove(at).1);
            for &(cell, _) in &terms {
                protected.set(cell as usize);
            }
            defined.set(cell as usize);
            found.push((cell, terms));
            false
        });
        drop((terms, uses, protected));
        {
            use ff::BatchInvert;
            // A term of a form has a nonzero weight.
            coefficients.iter_mut().batch_invert();
        }
        let definitions: BTreeMap<Cell, Vec<(Cell, Fp)>> = (found.into_iter())
            .zip(coefficients)
            .map(|((cell, terms), inverse)| {
                let definition = (terms.into_iter())
                    .map(|(cell, weight)| (cell, weight * inverse))
                    .collect();
                (cell, definition)
            })
            .collect();
        let mut rewrites = rewrites::Rewrites::default();
        if !definitions.is_empty() {
            // Many definitions have the same weights, and a gate with one
            // in place of a cell depends on the definition by its weights.
            let mut numbers = rewrites::Memo::<Vec<[u8; 32]>, Cell>::default();
            let weights: CellMap<Cell> = (definitions.iter())
                .map(|(cell, terms)| {
                    let weights = terms.iter().map(|(_, weight)| weight.to_repr());
                    let next = numbers.len() as Cell;
                    (*cell, *numbers.entry(weights.collect()).or_insert(next))
                })
                .collect();
            // Few gates read a cell that has a definition. Find them on all
            // workers. Their rewrites are then found again, in order.
            let reads = |(_, gate): &(usize, Gate)| gate.reads_any(&defined);
            #[cfg(feature = "multicore")]
            let reads: Vec<bool> = {
                use crate::multicore::prelude::*;
                self.gates.par_iter().map(reads).collect()
            };
            #[cfg(not(feature = "multicore"))]
            let reads: Vec<bool> = self.gates.iter().map(reads).collect();
            for ((_, gate), reads) in self.gates.iter_mut().zip(reads) {
                if !reads {
                    continue;
                }
                match gate {
                    Gate::Owned(expr) => expr.substitute_linear(&definitions, &defined),
                    Gate::Shaped(shape, cells) => {
                        *gate = rewrites.defined(shape, cells, &definitions, &weights, &defined);
                    }
                }
            }
        }
        if let Some(reserved) = reserved {
            self.inline_private_advice(&reserved, inlining == Inlining::Factored, rewrites);
        }
    }
}

/// Whether a fixed column is zero on a row, from the places of its rows'
/// values: a row is zero exactly if its place is 0. A column is given up to
/// its last row that is not zero, or further.
fn zero_at(column: &[u32], row: usize) -> bool {
    column.get(row).is_none_or(|&place| place == 0)
}

/// The gates that a block of rows keeps, and the cell of each gate that the
/// width of its cell stands for, with the numbers that the gate allows.
type Kept = (Vec<(usize, Gate)>, Vec<(Cell, u16)>);

/// The first leaf of a gate on a row that is each cell, by the cell. A gate
/// may have a hundred leaves, and looking through the ones before for
/// each takes their number squared.
struct FirstLeaves {
    /// A cell, the gate and row that it was entered for, and its leaf.
    entries: Vec<(Cell, u32, u16)>,
    /// What stands for the gate and row at hand. No entry has it at first.
    stamp: u32,
}

impl FirstLeaves {
    /// For gates of at most this many leaves.
    fn new(leaves: usize) -> Self {
        // At most half of the entries are ever taken, so a search ends.
        let entries = (2 * leaves).next_power_of_two().max(2);
        Self {
            entries: alloc::vec![(0, 0, 0); entries],
            stamp: 0,
        }
    }

    /// Forget the leaves, for the next gate or row.
    fn clear(&mut self) {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.entries.fill((0, 0, 0));
            self.stamp = 1;
        }
    }

    /// The first leaf that was `cell` since the last [`Self::clear`]:
    /// `leaf`, unless an earlier one was.
    fn first(&mut self, cell: Cell, leaf: u16) -> u16 {
        let mask = self.entries.len() - 1;
        let mut at = (cell.wrapping_mul(0x9E37_79B1) >> 16) as usize & mask;
        loop {
            let entry = &mut self.entries[at];
            if entry.1 != self.stamp {
                *entry = (cell, self.stamp, leaf);
                return leaf;
            }
            if entry.0 == cell {
                return entry.2;
            }
            at = (at + 1) & mask;
        }
    }
}

/// Whether a range of these numbers is all that a width says: the first
/// few numbers, a power of two of them, and at least two. `mask` has a bit
/// for each number of the range.
pub(crate) fn discharged_by_width(mask: u16) -> bool {
    let numbers = mask.count_ones();
    numbers >= 2 && numbers.is_power_of_two() && u32::from(mask) == (1u32 << numbers) - 1
}

/// A copy cycle can resolve an advice cell to another cell or to a fixed value.
/// Store the fixed values once per cycle so every advice cell only needs an index.
///
/// Most cells are in no cycle and resolve to themselves. Such a cell has no
/// entry, and the table has room only where a cell has one.
pub(super) struct CopyAliases {
    /// Nothing for a cell that resolves to itself. Otherwise the cell it
    /// resolves to, or the number of cells and the index of its constant.
    entries: cells::Numbered,
    /// How many cells the circuit has, advice and public.
    cells: Cell,
    constants: Vec<Fp>,
}

impl CopyAliases {
    fn new(advice_len: usize, cells: Cell) -> Self {
        Self {
            entries: cells::Numbered::new(advice_len),
            cells,
            constants: Vec::new(),
        }
    }

    /// Resolve `members` to `head`. An error if the cells and the
    /// constants together are more than an entry can name.
    fn set(&mut self, members: &[Cell], head: Atom) -> Result<(), &'static str> {
        if members.is_empty() {
            return Ok(());
        }
        let entry = match head {
            Atom::Cell(cell) => cell,
            Atom::Const(value) => {
                let entry = Cell::try_from(self.constants.len())
                    .ok()
                    .and_then(|index| self.cells.checked_add(index))
                    .ok_or("layout too large")?;
                self.constants.push(value);
                entry
            }
        };
        for &cell in members {
            (self.entries.set(cell as usize, entry)).map_err(|_| "layout too large")?;
        }
        Ok(())
    }

    fn get(&self, index: usize) -> Atom {
        let Some(entry) = self.entries.get(index) else {
            return Atom::Cell(index as Cell);
        };
        match entry.checked_sub(self.cells) {
            None => Atom::Cell(entry),
            Some(constant) => Atom::Const(self.constants[constant as usize]),
        }
    }

    #[cfg(debug_assertions)]
    pub(super) fn checks(&self) -> Vec<(Cell, Atom)> {
        (self.entries.numbered())
            .filter(|&(cell, entry)| cell as Cell != entry)
            .map(|(cell, _)| (cell as Cell, self.get(cell)))
            .collect()
    }
}

#[cfg(feature = "std")]
/// Check that every query names an existing column and that no selector remains.
/// A circuit can cache an expression from another constraint system, and
/// specialization indexes the columns without further checks.
fn queries_are_valid(data: &Assembled<Fp>) -> bool {
    fn valid(expr: &Expression<Fp>, columns: [usize; 3]) -> bool {
        match expr {
            Expression::Constant(_) => true,
            Expression::Selector(_) => false,
            Expression::Fixed(query) => query.column_index() < columns[0],
            Expression::Advice(query) => query.column_index() < columns[1],
            Expression::Instance(query) => query.column_index() < columns[2],
            Expression::Negated(a) | Expression::Scaled(a, _) => valid(a, columns),
            Expression::Sum(a, b) | Expression::Product(a, b) => {
                valid(a, columns) && valid(b, columns)
            }
        }
    }
    let columns = [
        data.fixed.len(),
        data.num_advice_columns(),
        data.num_instance_columns(),
    ];
    let lookups = data.lookups().iter().flat_map(|lookup| {
        lookup
            .input_expressions
            .iter()
            .chain(&lookup.table_expressions)
    });
    data.gate_polynomials()
        .chain(lookups)
        .all(|expr| valid(expr, columns))
}

impl Layout {
    #[cfg(feature = "std")]
    pub(super) fn compile(
        data: &Assembled<Fp>,
        instance: &InstanceShape,
        bound: &BTreeSet<CellAddress>,
    ) -> Result<(Self, CopyAliases), &'static str> {
        let rows = data.rows;
        let active = data.usable_rows.end;
        let perm = data.copy_cycles();
        if rows == 0 || active > rows {
            return Err("invalid layout rows");
        }
        const INCONSISTENT_QUERIES: &str = "inconsistent Halo 2 query metadata";
        if !queries_are_valid(data) {
            return Err(INCONSISTENT_QUERIES);
        }
        // Synthesis records assignments, but a rotated query can also read a
        // cell that was never assigned. Each physical cell needs its own binding.
        let mut delegated = vec![false; data.num_advice_columns()];
        for column in data.binary_bound_advice() {
            *delegated.get_mut(column).ok_or(INCONSISTENT_QUERIES)? = true;
        }
        let missing_binding =
            |column: usize, row| delegated[column] && !bound.contains(&(column, row));
        const MISSING_BINDING: &str = "a cell that requires a binary binding has none";
        if data
            .binary_bound_cells
            .iter()
            .any(|cell| !bound.contains(cell))
        {
            return Err(MISSING_BINDING);
        }
        // As in Halo 2, public inputs occupy usable rows only.
        if !instance.fits(data.num_instance_columns(), active) {
            return Err("unexpected instance layout");
        }
        let advice_len = data
            .num_advice_columns()
            .checked_mul(rows)
            .ok_or("layout too large")?;
        let cell_count = data
            .num_instance_columns()
            .checked_mul(rows)
            .and_then(|count| advice_len.checked_add(count))
            .filter(|&count| count <= Cell::MAX as usize)
            .ok_or("layout too large")?;
        // A zero-width instance cell is zero for every accepted instance.
        // Fold it and the zero padding before checking for blinded advice,
        // including when the cell is reached through a copy cycle.
        let mut widths = cells::Widths::new(cell_count);
        for column in 0..data.num_instance_columns() {
            for row in 0..rows {
                widths.set(
                    advice_len + column * rows + row,
                    instance.width(column, row),
                );
            }
        }
        let public_cell = |column: usize, row: usize, widths: &cells::Widths| {
            let index = advice_len + column * rows + row;
            if widths.get(index) == 0 {
                Atom::Const(Fp::ZERO)
            } else {
                Atom::Cell(index as Cell)
            }
        };
        let mut aliases = CopyAliases::new(advice_len, cell_count as Cell);
        let copy_columns = data.copy_columns();
        if perm.columns() != copy_columns.len()
            || perm.rows() != rows
            || copy_columns.iter().any(|&(kind, index)| {
                index
                    >= match kind {
                        Any::Advice => data.num_advice_columns(),
                        Any::Instance => data.num_instance_columns(),
                        Any::Fixed => data.fixed.len(),
                    }
            })
            || data.fixed.iter().any(|column| column.len() > rows)
        {
            return Err("invalid copy layout");
        }
        let copy_cells = copy_columns.len().checked_mul(rows);
        let mut seen = cells::Flags::new(copy_cells.ok_or("layout too large")?);
        let mut gates = Vec::new();
        // The rows of each advice column whose cells are in a cycle.
        let mut copied: Vec<Vec<u32>> = vec![Vec::new(); data.num_advice_columns()];
        // The cells of one cycle.
        let mut advice = Vec::new();
        let mut public = Vec::new();
        let kinds: Vec<(Vec<&Expression<Fp>>, Kinds)> = data
            .gate_polynomials()
            .map(|gate| {
                let mut leaves = Vec::new();
                queries(gate, &mut BTreeSet::new(), &mut leaves);
                (leaves, Kinds::default())
            })
            .collect();
        // Which kind of row a row is depends on a fixed leaf only through
        // its value. So the values of each column that a gate reads are
        // numbered once, zero as zero, and a row is asked for a number in
        // place of a value. Most fixed columns have few values, mostly in
        // runs, and the first few of a column are looked for among
        // themselves. A column of the windows of a fixed base has
        // thousands, each read by several gates, and a column with more
        // than a few has a table of them.
        const NUMBERED: usize = 64;
        let mut numbered = vec![false; data.fixed.len()];
        for leaf in kinds.iter().flat_map(|(leaves, _)| leaves) {
            if let Expression::Fixed(query) = leaf {
                numbered[query.column_index()] = true;
            }
        }
        type Numbers = std::collections::HashMap<
            <Fp as PrimeField>::Repr,
            u32,
            crate::circuit::binary_circuit::FormBuild,
        >;
        let number_columns = || -> Vec<Vec<u32>> {
            (0..data.fixed.len())
                .into_par_iter()
                .map(|column| {
                    if !numbered[column] {
                        return Vec::new();
                    }
                    let mut known: Vec<Fp> = Vec::new();
                    // The numbers of the values, once there are more than a few.
                    let mut many = Numbers::default();
                    // A row says where its value is among the values of the
                    // column, and is zero exactly if that is the first place.
                    // So a value is looked for once for each place that holds
                    // it, when the first row refers to the place: the values
                    // are numbered in the order of the rows, as before.
                    let column = &data.fixed[column];
                    let values = column.values();
                    // The number of the value in each place, or zero until a
                    // row refers to it. No value but zero has the number zero.
                    let mut number_of = vec![0u32; values.len()];
                    (column.places().iter())
                        .map(|&place| {
                            if place == 0 {
                                return 0;
                            }
                            let number = &mut number_of[place as usize];
                            if *number == 0 {
                                let value = values[place as usize];
                                *number = if !many.is_empty() {
                                    let next = many.len() as u32 + 1;
                                    *many.entry(value.to_repr()).or_insert(next)
                                } else if let Some(at) = known.iter().position(|&v| v == value) {
                                    at as u32 + 1
                                } else if known.len() < NUMBERED {
                                    known.push(value);
                                    known.len() as u32
                                } else {
                                    many.extend(
                                        (known.iter().zip(1..)).map(|(v, at)| (v.to_repr(), at)),
                                    );
                                    let next = many.len() as u32 + 1;
                                    many.insert(value.to_repr(), next);
                                    next
                                };
                            }
                            *number
                        })
                        .collect()
                })
                .collect()
        };
        // The numbers depend on the fixed columns alone, and the cycles
        // are followed on one thread, a cell at a time. So the workers
        // number the columns beside that.
        // A cell that no copy names is alone in its cycle, so only the
        // others are looked at, in the order of the cells.
        let mut cycles = || -> Result<(), &'static str> {
            for (column, row) in perm.named() {
                // A cell of a cycle that was followed already is seen, and
                // nearly all the cells that a copy names are such.
                if seen.get(column * rows + row) {
                    continue;
                }
                let Some(cycle) = perm.cycle(column, row) else {
                    continue;
                };
                advice.clear();
                public.clear();
                let mut constant = None;
                for (column, row) in cycle {
                    if column >= copy_columns.len()
                        || row >= active
                        || seen.set(column * rows + row)
                    {
                        return Err("invalid active copy cycle");
                    }
                    let (kind, index) = copy_columns[column];
                    let atom = match kind {
                        // A copy may replace the original address by a constant,
                        // public input or another advice cell during specialization.
                        Any::Advice if missing_binding(index, row) => return Err(MISSING_BINDING),
                        Any::Advice => Atom::Cell((index * rows + row) as Cell),
                        Any::Instance => public_cell(index, row, &widths),
                        Any::Fixed => Atom::Const(data.fixed_cell(index, row)),
                    };
                    match atom {
                        Atom::Cell(cell) if kind == Any::Advice => advice.push(cell),
                        Atom::Cell(cell) => public.push(cell),
                        Atom::Const(value) => {
                            if constant.replace(value).is_some_and(|other| value != other) {
                                return Err("copy constants disagree");
                            }
                        }
                    }
                }
                let head = match constant {
                    Some(value) => Atom::Const(value),
                    None => Atom::Cell(*public.first().or_else(|| advice.first()).unwrap()),
                };
                aliases.set(&advice, head)?;
                for &cell in &advice {
                    copied[cell as usize / rows].push((cell as usize % rows) as u32);
                }
                for &cell in &public {
                    let value = Atom::Cell(cell);
                    if value != head {
                        // Keep the public equality even when subsequent queries
                        // can use the zero forced by this cycle.
                        if head == Atom::Const(Fp::ZERO) {
                            widths.set(cell as usize, 0);
                        }
                        gates.push((
                            usize::MAX,
                            Expr::add(Expr::Atom(value), Expr::neg(Expr::Atom(head))).into(),
                        ));
                    }
                }
            }
            Ok(())
        };
        let (followed, numbers) = crate::multicore::join(&mut cycles, number_columns);
        followed?;

        // A declared width holds for every cell of the column, assigned or not,
        // and for whatever a copy replaces the cell by.
        let mut narrowed_public = Vec::new();
        for (column, width) in data.advice_widths() {
            if column >= data.num_advice_columns() || !(1..Fp::NUM_BITS as usize).contains(&width) {
                return Err(INCONSISTENT_QUERIES);
            }
            // A cell that is in no cycle stands for itself, and nearly all
            // of a column are such. So the column is narrowed as a whole,
            // and then the cells of cycles are given back what they had
            // and looked up, in the order of the rows.
            let copied = &mut copied[column];
            copied.sort_unstable();
            widths.narrow_but(column * rows..(column + 1) * rows, copied, width as u8);
            for &row in copied.iter() {
                let row = row as usize;
                match aliases.get(column * rows + row) {
                    Atom::Cell(cell) if usize::from(widths.get(cell as usize)) > width => {
                        widths.set(cell as usize, width as u8);
                        if cell as usize >= advice_len {
                            narrowed_public.push(cell);
                        }
                    }
                    Atom::Cell(_) => {}
                    Atom::Const(value) if usize::from(bits(value)) > width => {
                        return Err("a constant exceeds the width of its advice column");
                    }
                    Atom::Const(_) => {}
                }
            }
        }

        // A fixed factor disables most gates on most rows. A product whose
        // left factor is zero is zero without specializing the right one.
        fn specialize_with(expr: &Expression<Fp>, leaf: &impl Fn(&Expression<Fp>) -> Expr) -> Expr {
            match expr {
                Expression::Negated(a) => Expr::neg(specialize_with(a, leaf)),
                Expression::Sum(a, b) => {
                    Expr::add(specialize_with(a, leaf), specialize_with(b, leaf))
                }
                Expression::Product(a, b) => {
                    let a = specialize_with(a, leaf);
                    if a.constant_value() == Some(Fp::ZERO) {
                        return a;
                    }
                    Expr::mul(a, specialize_with(b, leaf))
                }
                Expression::Scaled(a, factor) => Expr::scale(specialize_with(a, leaf), *factor),
                leaf_expression => leaf(leaf_expression),
            }
        }
        // The row that a rotation of a row is. A circuit has a power of two
        // rows, and then no division finds it.
        let mask = rows.is_power_of_two().then(|| rows - 1);
        let rotated = move |row: usize, rotation: i32| {
            let at = row as i64 + i64::from(rotation);
            match mask {
                Some(mask) => at as usize & mask,
                None => at.rem_euclid(rows as i64) as usize,
            }
        };
        // What a leaf of a gate is on a row.
        let atom_at = |leaf: &Expression<Fp>, row: usize| {
            let at = |rotation| rotated(row, rotation);
            match leaf {
                Expression::Constant(value) => Atom::Const(*value),
                Expression::Selector(_) => unreachable!("compressed selectors"),
                Expression::Fixed(query) => {
                    Atom::Const(data.fixed_cell(query.column_index(), at(query.rotation().0)))
                }
                Expression::Advice(query) => {
                    aliases.get(query.column_index() * rows + at(query.rotation().0))
                }
                Expression::Instance(query) => {
                    public_cell(query.column_index(), at(query.rotation().0), &widths)
                }
                _ => unreachable!("interior nodes are handled by the caller"),
            }
        };
        let specialize = |expr: &Expression<Fp>, row| {
            specialize_with(expr, &|leaf| Expr::Atom(atom_at(leaf, row)))
        };
        // The constant that `specialize` would give, or `None` if it would
        // give anything else, without building the expression. A table is
        // all constants, on every row.
        fn constant_with(
            expr: &Expression<Fp>,
            leaf: &impl Fn(&Expression<Fp>) -> Option<Fp>,
        ) -> Option<Fp> {
            match expr {
                Expression::Negated(a) => constant_with(a, leaf).map(|value| -value),
                Expression::Sum(a, b) => {
                    let a = constant_with(a, leaf);
                    let b = constant_with(b, leaf);
                    Some(a? + b?)
                }
                Expression::Product(a, b) => {
                    let a = constant_with(a, leaf);
                    if a == Some(Fp::ZERO) {
                        return a;
                    }
                    match (a, constant_with(b, leaf)) {
                        (Some(a), Some(b)) => Some(a * b),
                        // A product with zero is zero, whatever the other
                        // factor is.
                        (Some(c), None) | (None, Some(c)) => (c == Fp::ZERO).then_some(c),
                        (None, None) => None,
                    }
                }
                Expression::Scaled(a, factor) if *factor == Fp::ZERO => {
                    let _ = a;
                    Some(Fp::ZERO)
                }
                Expression::Scaled(a, factor) => constant_with(a, leaf).map(|value| value * factor),
                leaf_expression => leaf(leaf_expression),
            }
        }
        let constant_at = |expr: &Expression<Fp>, row| {
            let at = |rotation| rotated(row, rotation);
            let constant = |atom| match atom {
                Atom::Const(value) => Some(value),
                Atom::Cell(_) => None,
            };
            constant_with(expr, &|leaf| match leaf {
                Expression::Constant(value) => Some(*value),
                Expression::Selector(_) => unreachable!("compressed selectors"),
                Expression::Fixed(query) => {
                    Some(data.fixed_cell(query.column_index(), at(query.rotation().0)))
                }
                Expression::Advice(query) => {
                    constant(aliases.get(query.column_index() * rows + at(query.rotation().0)))
                }
                Expression::Instance(query) => constant(public_cell(
                    query.column_index(),
                    at(query.rotation().0),
                    &widths,
                )),
                _ => unreachable!("interior nodes are handled by the caller"),
            })
        };
        // Check surviving reads after disabled terms have folded away and before
        // linear elimination can remove a cell and its defining gate.
        let check_advice = |expr: &Expr, blinded| {
            let mut result = Ok(());
            expr.visit_cells(&mut |cell| {
                let cell = cell as usize;
                if cell < advice_len {
                    let row = cell % rows;
                    if row >= active {
                        result = Err(blinded);
                    } else if missing_binding(cell / rows, row) {
                        result = Err(MISSING_BINDING);
                    }
                }
            });
            result
        };
        // Whether `check_advice` turns down an expression for this cell.
        let unreadable = |cell: Cell| {
            let cell = cell as usize;
            cell < advice_len
                && (cell % rows >= active || missing_binding(cell / rows, cell % rows))
        };
        // A custom gate on a final row can still query a usable cell by rotation.
        // Rows are independent. Each block keeps its rows in order, and the
        // blocks are joined in order, so the gates and the first error are
        // those of a single pass.
        //
        // Most gates begin with a fixed column that switches them off on
        // most rows: `specialize_with` returns zero as soon as the left
        // factor of a product is zero. Find that column once for each gate,
        // so that a row where it is zero costs one lookup.
        fn guard(expr: &Expression<Fp>) -> Option<usize> {
            match expr {
                Expression::Negated(a) | Expression::Scaled(a, _) | Expression::Product(a, _) => {
                    guard(a)
                }
                Expression::Fixed(query) if query.rotation().0 == 0 => Some(query.column_index()),
                _ => None,
            }
        }
        let guards: Vec<Option<&[u32]>> = data
            .gate_polynomials()
            .map(|gate| match gate {
                // A lone fixed column is not a product, and is not zero for
                // this reason alone.
                Expression::Product(..) | Expression::Negated(_) | Expression::Scaled(..) => {
                    guard(gate).map(|column| data.fixed[column].places())
                }
                _ => None,
            })
            .collect();
        // A gate at one row and at another is mostly the same expression
        // over other cells. What the expression is, apart from its cells,
        // depends on the constants among the leaves of the gate and on
        // which of the others are the same cell: `specialize_with` folds
        // constants and does not look at a cell. So the expression is built
        // for the first row of each kind, as a `Shape`, and every other row
        // of the kind is given the shape and its own cells.
        //
        // The distinct columns that a gate reads, each at a rotation.
        fn queries<'a>(
            expr: &'a Expression<Fp>,
            seen: &mut BTreeSet<(u8, usize, i32)>,
            leaves: &mut Vec<&'a Expression<Fp>>,
        ) {
            let query = match expr {
                Expression::Constant(_) | Expression::Selector(_) => return,
                Expression::Fixed(query) => (0, query.column_index(), query.rotation().0),
                Expression::Advice(query) => (1, query.column_index(), query.rotation().0),
                Expression::Instance(query) => (2, query.column_index(), query.rotation().0),
                Expression::Negated(a) | Expression::Scaled(a, _) => {
                    return queries(a, seen, leaves);
                }
                Expression::Sum(a, b) | Expression::Product(a, b) => {
                    queries(a, seen, leaves);
                    return queries(b, seen, leaves);
                }
            };
            if seen.insert(query) {
                leaves.push(expr);
            }
        }
        /// What a gate is on the rows of one kind.
        #[derive(Clone)]
        enum Kind {
            Zero,
            Fails,
            /// The shape, and for each of its cells a leaf of the gate that
            /// is the cell.
            Shape(Arc<Shape>, Arc<[u16]>),
        }
        type Kinds = std::sync::RwLock<
            std::collections::HashMap<Vec<u8>, Kind, crate::circuit::binary_circuit::FormBuild>,
        >;
        // Not a cell.
        const CONSTANT: Cell = Cell::MAX;
        let check_gate = |gate: &Gate, blinded| match gate {
            Gate::Shaped(_, cells) if cells.iter().all(|&cell| !unreadable(cell)) => Ok(()),
            // The error is that of the last cell at fault in the order of
            // the expression.
            gate => check_advice(&gate.to_expr(), blinded),
        };
        // Keep a gate of a kind, with the leaves of the gate on its row.
        //
        // Most gates of a circuit say that an advice cell is one of the
        // first few numbers, a power of two of them. The width of the cell
        // says that too once it is narrowed to them, which it is below.
        // Such a gate has no other use: no pass rewrites it, since a cell
        // of that width is neither defined by other cells nor put in their
        // place, and the compiler writes nothing for it. So it is not
        // kept, only its cell with the numbers.
        let keep = |kind: &Kind, id: usize, cells: &[Cell], kept: &mut Kept| {
            match kind {
                Kind::Zero => {}
                Kind::Fails => return Err("constant gate fails"),
                Kind::Shape(shape, leaves) => {
                    if let (Some((_, mask)), &[leaf]) = (shape.range, &leaves[..])
                        && discharged_by_width(mask)
                        && let cell = cells[leaf as usize]
                        && (cell as usize) < advice_len
                        && !unreadable(cell)
                    {
                        kept.1.push((cell, mask));
                        return Ok(());
                    }
                    let cells = leaves.iter().map(|&leaf| cells[leaf as usize]);
                    let gate = Gate::Shaped(shape.clone(), cells.collect());
                    check_gate(&gate, "gate queries blinded advice")?;
                    kept.0.push((id, gate));
                }
            }
            Ok(())
        };
        const BLOCK: usize = 256;
        // The gates of a circuit have few guard columns among them, and a
        // column is zero on most rows. So a block reads each column once,
        // and then goes over the gates that are on somewhere in it.
        let polynomials: Vec<&Expression<Fp>> = data.gate_polynomials().collect();
        let mut guard_columns: Vec<&[u32]> = Vec::new();
        let guard_of: Vec<Option<usize>> = (guards.iter())
            .map(|guard| {
                guard.map(|column| {
                    let known = (guard_columns.iter())
                        .position(|other| core::ptr::eq(other.as_ptr(), column.as_ptr()));
                    known.unwrap_or_else(|| {
                        guard_columns.push(column);
                        guard_columns.len() - 1
                    })
                })
            })
            .collect();
        let most_leaves = kinds.iter().map(|(leaves, _)| leaves.len()).max();
        let most_leaves = most_leaves.unwrap_or(0);
        let gate_blocks = || -> Vec<Result<Kept, &'static str>> {
            (0..rows.div_ceil(BLOCK))
                .into_par_iter()
                .map(|block| {
                    let mut kept = Kept::default();
                    let block = block * BLOCK..rows.min((block + 1) * BLOCK);
                    // The rows of the block that each guard column is not
                    // zero on, a bit each.
                    let on: Vec<[u64; BLOCK / 64]> = (guard_columns.iter())
                        .map(|column| {
                            let mut on = [0; BLOCK / 64];
                            // The rows after the last of a column are zero.
                            let end = block.end.min(column.len());
                            let given = column.get(block.start..end).unwrap_or(&[]);
                            for (at, value) in given.iter().enumerate() {
                                on[at / 64] |= u64::from(*value != 0) << (at % 64);
                            }
                            on
                        })
                        .collect();
                    let live: Vec<usize> = (0..polynomials.len())
                        .filter(|&id| guard_of[id].is_none_or(|guard| on[guard] != [0; BLOCK / 64]))
                        .collect();
                    // The leaves of a gate on a row that are cells, and what
                    // says which kind of row it is.
                    let mut cells: Vec<Cell> = Vec::new();
                    let mut key: Vec<u8> = Vec::new();
                    let mut first_leaves = FirstLeaves::new(most_leaves);
                    // A gate is mostly of one kind on the rows that follow each
                    // other. So the kind of the last row of each gate is kept
                    // here with what said so, and the kinds of the gate are
                    // asked only when a row says otherwise.
                    let mut last: Vec<Option<(Vec<u8>, Kind)>> =
                        kinds.iter().map(|_| None).collect();
                    for row in block.clone() {
                        let at = row - block.start;
                        for &id in &live {
                            if guard_of[id]
                                .is_some_and(|guard| on[guard][at / 64] >> (at % 64) & 1 == 0)
                            {
                                continue;
                            }
                            let gate = polynomials[id];
                            let (leaves, known) = &kinds[id];
                            cells.clear();
                            key.clear();
                            first_leaves.clear();
                            for leaf in leaves {
                                if let Expression::Fixed(query) = leaf
                                    && let numbers = &numbers[query.column_index()]
                                    && !numbers.is_empty()
                                {
                                    let at = rotated(row, query.rotation().0);
                                    // The rows after the last of a column are zero.
                                    match numbers.get(at).copied().unwrap_or(0) {
                                        0 => key.push(0),
                                        number => {
                                            key.push(3);
                                            key.extend_from_slice(&number.to_le_bytes());
                                        }
                                    }
                                    cells.push(CONSTANT);
                                    continue;
                                }
                                match atom_at(leaf, row) {
                                    Atom::Const(value) => {
                                        if value == Fp::ZERO {
                                            key.push(0);
                                        } else {
                                            key.push(1);
                                            key.extend_from_slice(value.to_repr().as_ref());
                                        }
                                        cells.push(CONSTANT);
                                    }
                                    Atom::Cell(cell) => {
                                        // The first leaf that is this cell.
                                        let first = first_leaves.first(cell, cells.len() as u16);
                                        key.push(2);
                                        key.extend_from_slice(&first.to_le_bytes());
                                        cells.push(cell);
                                    }
                                }
                            }
                            let last = &mut last[id];
                            if let Some((_, kind)) =
                                (last.as_ref()).filter(|(known, _)| *known == key)
                            {
                                keep(kind, id, &cells, &mut kept)?;
                                continue;
                            }
                            let kind = known
                                .read()
                                .expect("no panic with the lock")
                                .get(&key[..])
                                .cloned();
                            let kind = kind.unwrap_or_else(|| {
                                let expression = specialize(gate, row);
                                let kind = match expression.constant_value() {
                                    Some(c) if c == Fp::ZERO => Kind::Zero,
                                    Some(_) => Kind::Fails,
                                    None => {
                                        let (shape, distinct) = Shape::of(expression);
                                        let leaf = |cell: &Cell| {
                                            let leaf = cells.iter().position(|other| other == cell);
                                            leaf.expect("a cell of a gate is a leaf of it") as u16
                                        };
                                        Kind::Shape(
                                            Arc::new(shape),
                                            distinct.iter().map(leaf).collect(),
                                        )
                                    }
                                };
                                let mut known = known.write().expect("no panic with the lock");
                                known.entry(key.clone()).or_insert(kind).clone()
                            });
                            keep(&kind, id, &cells, &mut kept)?;
                            match last {
                                Some((known, of)) => {
                                    known.clone_from(&key);
                                    *of = kind;
                                }
                                None => *last = Some((key.clone(), kind)),
                            }
                        }
                    }
                    Ok(kept)
                })
                .collect()
        };
        // A lookup's table and inputs depend on the lookup alone, and a
        // circuit has a couple of dozen, most of them short. So they are
        // read on all workers, each with its rows on all workers too, and
        // grouped in order afterwards. The first error in the order of the
        // lookups, and of the rows within one, is the one reported.
        type Table = Vec<Vec<<Fp as PrimeField>::Repr>>;
        // Whether two expressions are the same on every row.
        fn same(a: &Expression<Fp>, b: &Expression<Fp>) -> bool {
            use Expression::*;
            match (a, b) {
                (Constant(a), Constant(b)) => a == b,
                (Fixed(a), Fixed(b)) => {
                    (a.column_index(), a.rotation().0) == (b.column_index(), b.rotation().0)
                }
                (Advice(a), Advice(b)) => {
                    (a.column_index(), a.rotation().0) == (b.column_index(), b.rotation().0)
                }
                (Instance(a), Instance(b)) => {
                    (a.column_index(), a.rotation().0) == (b.column_index(), b.rotation().0)
                }
                (Negated(a), Negated(b)) => same(a, b),
                (Sum(a, c), Sum(b, d)) | (Product(a, c), Product(b, d)) => same(a, b) && same(c, d),
                (Scaled(a, c), Scaled(b, d)) => c == d && same(a, b),
                _ => false,
            }
        }
        // Most lookups of a circuit are in one of a few tables, and a table
        // is read on every row. So each distinct table is read once: by the
        // first lookup that has its expressions.
        let table_of: Vec<usize> = (0..data.lookups().len())
            .map(|index| {
                let table = &data.lookups()[index].table_expressions;
                let first = data.lookups()[..index].iter().position(|earlier| {
                    let earlier = &earlier.table_expressions;
                    earlier.len() == table.len()
                        && earlier.iter().zip(table).all(|(a, b)| same(a, b))
                });
                first.unwrap_or(index)
            })
            .collect();
        let read_table = |index: usize| -> Option<Result<Table, &'static str>> {
            if table_of[index] != index {
                return None;
            }
            let lookup = &data.lookups()[index];
            // The distinct rows of the table, in order. Outside the table
            // itself one row repeats, so drop the runs of equal rows before
            // sorting what is left.
            // A row is kept only where it differs from the one before it,
            // so that a run takes one allocation.
            const PIECE: usize = 1 << 10;
            let pieces: Vec<Option<Vec<Vec<Fp>>>> = (0..active.div_ceil(PIECE))
                .into_par_iter()
                .map(|piece| {
                    let mut kept: Vec<Vec<Fp>> = Vec::new();
                    let mut values = Vec::with_capacity(lookup.table_expressions.len());
                    for row in piece * PIECE..active.min((piece + 1) * PIECE) {
                        values.clear();
                        for expr in &lookup.table_expressions {
                            values.push(constant_at(expr, row)?);
                        }
                        if kept.last() != Some(&values) {
                            kept.push(values.clone());
                        }
                    }
                    Some(kept)
                })
                .collect();
            let table_rows = pieces.into_iter().collect::<Option<Vec<_>>>();
            let Some(table_rows) = table_rows else {
                return Some(Err("private table"));
            };
            let mut table_rows: Vec<Vec<Fp>> = table_rows.into_iter().flatten().collect();
            // Only a row that differs from the one before it is turned into
            // bytes.
            table_rows.dedup();
            let mut table: Table = table_rows
                .into_iter()
                .map(|row| row.iter().map(Fp::to_repr).collect())
                .collect();
            table.sort_unstable();
            table.dedup();
            Some(Ok(table))
        };
        let read_lookups = || {
            let tables: Vec<_> = (0..data.lookups().len())
                .into_par_iter()
                .map(read_table)
                .collect();
            let read = |index: usize| -> Result<(Table, Vec<Vec<Expr>>), &'static str> {
                let lookup = &data.lookups()[index];
                let table = tables[table_of[index]]
                    .as_ref()
                    .expect("the first lookup in a table reads it");
                let table = table.as_ref().map_err(|&error| error)?;
                // An input that begins with a fixed column is zero on the rows
                // where the column is zero, as a gate is. On a row where every
                // input is, the row is all zeros, which is in the table or not
                // whatever the row.
                let input_guards: Option<Vec<&[u32]>> = (lookup.input_expressions.iter())
                    .map(|expr| guard(expr).map(|column| data.fixed[column].places()))
                    .collect();
                let zeros = vec![Fp::ZERO.to_repr(); lookup.input_expressions.len()];
                let zeros_in_table = table.binary_search(&zeros).is_ok();
                // Each row is checked where it is specialized. A row of
                // constants has to be in the table and is then dropped, and any
                // other row is kept. The first error in the order of the rows is
                // the one reported.
                //
                // Most lookups keep few of their rows, and most rows are
                // of the first kind. So the rows are read a block at a
                // time, a block gives only the rows that it keeps, and a
                // block where every guard is zero throughout is not read
                // row by row.
                let all_zero = |block: &core::ops::Range<usize>| {
                    zeros_in_table
                        && input_guards.as_ref().is_some_and(|guards| {
                            guards.iter().all(|column| {
                                let end = block.end.min(column.len());
                                let given = column.get(block.start..end).unwrap_or(&[]);
                                given.iter().all(|&place| place == 0)
                            })
                        })
                };
                let read_row = |row: usize| -> Result<Option<Vec<Expr>>, &'static str> {
                    if let Some(guards) = &input_guards
                        && guards.iter().all(|column| zero_at(column, row))
                    {
                        return if zeros_in_table {
                            Ok(None)
                        } else {
                            Err("constant lookup fails")
                        };
                    }
                    let values = lookup
                        .input_expressions
                        .iter()
                        .map(|expr| specialize(expr, row))
                        .collect::<Vec<_>>();
                    let constants = values
                        .iter()
                        .map(|expr| expr.constant_value().map(|value| value.to_repr()))
                        .collect::<Option<Vec<_>>>();
                    if let Some(constants) = constants {
                        if table.binary_search(&constants).is_err() {
                            return Err("constant lookup fails");
                        }
                        return Ok(None);
                    }
                    for value in &values {
                        check_advice(value, "lookup queries blinded advice")?;
                    }
                    Ok(Some(values))
                };
                let input_blocks: Vec<Result<Vec<Vec<Expr>>, &'static str>> = (0..active
                    .div_ceil(BLOCK))
                    .into_par_iter()
                    .map(|block| {
                        let block = block * BLOCK..active.min((block + 1) * BLOCK);
                        let mut kept = Vec::new();
                        if all_zero(&block) {
                            return Ok(kept);
                        }
                        for row in block {
                            kept.extend(read_row(row)?);
                        }
                        Ok(kept)
                    })
                    .collect();
                let mut inputs = Vec::new();
                for kept in input_blocks {
                    inputs.extend(kept?);
                }
                Ok((table.clone(), inputs))
            };
            (0..data.lookups().len())
                .into_par_iter()
                .map(read)
                .collect::<Vec<_>>()
        };
        // The gates and the lookups are read apart, so they are read at the
        // same time. An error of a gate comes before one of a lookup.
        let (blocks, read) = crate::multicore::join(gate_blocks, read_lookups);
        // One allocation for all of them, in place of one that grows.
        let kept = |block: &Result<Kept, _>| block.as_ref().map_or(0, |kept| kept.0.len());
        gates.reserve_exact(blocks.iter().map(kept).sum());
        let mut discharged = Vec::new();
        for block in blocks {
            let (kept, narrow) = block?;
            gates.extend(kept);
            discharged.push(narrow);
        }
        let mut groups = BTreeMap::new();
        for (lookup, read) in data.lookups().iter().zip(read) {
            let (table, inputs) = read?;
            groups
                .entry((table, lookup.key_positions.clone()))
                .or_insert_with(Vec::new)
                .extend(inputs);
        }
        let lookups: Vec<_> = groups
            .into_iter()
            .filter(|(_, inputs)| !inputs.is_empty())
            .map(|((table, key_positions), inputs)| Lookup {
                key_positions,
                table: table
                    .into_iter()
                    .map(|row| {
                        row.into_iter()
                            .map(|encoded| Fp::from_repr_vartime(encoded).unwrap())
                            .collect()
                    })
                    .collect(),
                inputs,
            })
            .collect();
        for lookup in &lookups {
            let widths_by_column = lookup.column_widths();
            for input in &lookup.inputs {
                for (expr, &width) in input.iter().zip(&widths_by_column) {
                    if let Some(Atom::Cell(cell)) = expr.atom() {
                        widths.narrow(cell as usize, width);
                    }
                }
            }
        }
        // Whether a gate is a range check depends on the gate alone, so ask
        // every gate on all workers, and then narrow the cells in order.
        let ranges: Vec<_> = (0..gates.len())
            .into_par_iter()
            .map(|gate| gates[gate].1.range())
            .collect();
        let discharged = discharged.into_iter().flatten();
        for (cell, mask) in ranges.into_iter().flatten().chain(discharged) {
            let high = u16::BITS - mask.leading_zeros() - 1;
            widths.narrow(cell as usize, high_bits(u64::from(high)));
        }
        Ok((
            Self {
                gates,
                lookups,
                widths,
                narrowed_public,
                rows,
                active,
                advice_len,
            },
            aliases,
        ))
    }

    /// Resolve an active advice address through the same aliases as gate queries.
    pub(super) fn resolve(
        &self,
        aliases: &CopyAliases,
        (column, row): CellAddress,
    ) -> Result<Atom, &'static str> {
        if column >= self.advice_len / self.rows || row >= self.active {
            return Err("binary binding outside active advice");
        }
        Ok(aliases.get(column * self.rows + row))
    }

    pub(crate) fn bound(&mut self, atom: Atom, width: usize) -> Result<(), &'static str> {
        if width == 0 || width > Fp::NUM_BITS as usize {
            return Err("invalid binary binding width");
        }
        match atom {
            Atom::Cell(cell) => self.widths.narrow(cell as usize, width as u8),
            Atom::Const(value) if usize::from(bits(value)) > width => {
                return Err("binary binding constant exceeds its width");
            }
            Atom::Const(_) => {}
        }
        Ok(())
    }

    pub(crate) fn propagate_widths(&mut self) {
        propagate_narrow_words(&self.gates, &mut self.widths);
    }
}

/// Narrow the cells that the small rows of the gates show to be narrow.
fn propagate_narrow_words(gates: &[(usize, Gate)], widths: &mut cells::Widths) {
    // BLAKE2b's packing rows express a wider word as a nonnegative
    // bounded sum of earlier nibbles. Infer those widths from the equality.
    // A gate's row depends on the gate alone, so the rows are read in
    // pieces of the gates on all workers. They stay in the order of the
    // gates. Most gates have no row, and those are left out.
    //
    // The rows of a piece are kept together: for each its constant, how
    // many terms it has and what the form is at most, and then the terms
    // of all of them. A row of its own for each gate would be thousands of
    // small lists to make and to free.
    type Rows = (Vec<(i64, u32, i8)>, Vec<(Cell, i64)>);
    const PIECE: usize = 1 << 11;
    let read = |gates: &[(usize, Gate)]| {
        let (mut rows, mut terms) = Rows::default();
        for (_, gate) in gates {
            let start = terms.len();
            // A boolean check is a product of a form and one less: the
            // form is at most one.
            if let Some((constant, boolean)) = gate.narrow_row(&mut terms) {
                rows.push((constant, (terms.len() - start) as u32, i8::from(boolean)));
            }
        }
        (rows, terms)
    };
    #[cfg(feature = "multicore")]
    let pieces: Vec<Rows> = {
        use crate::multicore::prelude::*;
        gates.par_chunks(PIECE).map(read).collect()
    };
    #[cfg(not(feature = "multicore"))]
    let pieces: Vec<Rows> = gates.chunks(PIECE).map(read).collect();
    // Each row, in the order of the gates.
    let rows = || {
        pieces.iter().flat_map(|(rows, terms)| {
            let mut at = 0;
            rows.iter().map(move |&(constant, len, upper)| {
                let start = at;
                at += len as usize;
                (constant, &terms[start..at], upper)
            })
        })
    };
    loop {
        let mut changed = false;
        const INFER_WIDTH: u8 = 80;
        for (constant, terms, upper) in rows() {
            for &(cell, coefficient) in terms {
                if coefficient.unsigned_abs() != 1
                    || terms.iter().any(|(other, _)| {
                        cell != *other && widths.get(*other as usize) > INFER_WIDTH
                    })
                {
                    continue;
                }
                let (lo, hi) = terms.iter().filter(|(other, _)| cell != *other).fold(
                    (i128::from(constant), i128::from(constant)),
                    |(lo, hi), &(other, factor)| {
                        let bound = (1i128 << widths.get(other as usize)) - 1;
                        let delta = i128::from(factor) * bound;
                        (lo + delta.min(0), hi + delta.max(0))
                    },
                );
                let (lo, hi) = if coefficient == 1 {
                    (-hi, i128::from(upper) - lo)
                } else {
                    (lo - i128::from(upper), hi)
                };
                if lo >= 0 && hi < (1i128 << INFER_WIDTH) {
                    let inferred = (128 - hi.leading_zeros()) as u8;
                    if inferred < widths.get(cell as usize) {
                        widths.set(cell as usize, inferred);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
}

pub fn bits(value: Fp) -> u8 {
    let repr = value.to_repr();
    repr.iter().rposition(|&byte| byte != 0).map_or(0, |i| {
        (8 * i + (8 - repr[i].leading_zeros() as usize)) as u8
    })
}

fn high_bits(value: u64) -> u8 {
    (64 - value.leading_zeros()) as u8
}

fn unsigned_64(value: Fp) -> Option<u64> {
    let bytes = value.to_repr();
    bytes[8..]
        .iter()
        .all(|&byte| byte == 0)
        .then(|| u64::from_le_bytes(bytes[..8].try_into().unwrap()))
}

fn small_signed(value: Fp) -> Option<i64> {
    let bound = u64::from(u32::MAX);
    unsigned_64(value)
        .filter(|c| *c <= bound)
        .map(|c| c as i64)
        .or_else(|| {
            unsigned_64(-value)
                .filter(|c| *c <= bound)
                .map(|c| -(c as i64))
        })
}

#[cfg(test)]
mod query_tests {
    use super::*;
    use halo2_proofs::{
        plonk::{ConstraintSystem, backend::Assembly},
        poly::Rotation,
    };

    #[test]
    fn a_cell_of_a_cycle_resolves_to_the_head_of_the_cycle() {
        // Five advice cells and two public ones.
        let mut aliases = CopyAliases::new(5, 7);
        aliases.set(&[0, 3], Atom::Cell(0)).unwrap();
        aliases.set(&[1], Atom::Cell(6)).unwrap();
        aliases.set(&[2], Atom::Const(Fp::from(9))).unwrap();
        aliases.set(&[], Atom::Const(Fp::from(5))).unwrap();
        let resolved: Vec<Atom> = (0..5).map(|cell| aliases.get(cell)).collect();
        let expected = [
            Atom::Cell(0),
            Atom::Cell(6),
            Atom::Const(Fp::from(9)),
            Atom::Cell(0),
            Atom::Cell(4),
        ];
        assert_eq!(resolved, expected);
        // A cycle without members keeps no constant.
        assert_eq!(aliases.constants, [Fp::from(9)]);
        // Every cell that resolves to another, with what it resolves to.
        #[cfg(debug_assertions)]
        let checks = [
            (1, Atom::Cell(6)),
            (2, Atom::Const(Fp::from(9))),
            (3, Atom::Cell(0)),
        ];
        #[cfg(debug_assertions)]
        assert_eq!(aliases.checks(), checks);
    }

    #[test]
    fn a_constant_past_the_last_entry_is_refused() {
        // The cells take every entry, and the largest cell has the last.
        let mut aliases = CopyAliases::new(2, Cell::MAX);
        assert_eq!(aliases.set(&[0], Atom::Cell(Cell::MAX - 1)), Ok(()));
        assert_eq!(aliases.get(0), Atom::Cell(Cell::MAX - 1));
        let one = Atom::Const(Fp::ONE);
        assert_eq!(aliases.set(&[1], one), Err("layout too large"));
        assert_eq!(aliases.get(1), Atom::Cell(1));
        // With one cell fewer there is an entry for one constant.
        let mut aliases = CopyAliases::new(2, Cell::MAX - 1);
        assert_eq!(aliases.set(&[0], one), Ok(()));
        assert_eq!(aliases.set(&[1], one), Err("layout too large"));
        assert_eq!((aliases.get(0), aliases.get(1)), (one, Atom::Cell(1)));
    }

    #[test]
    fn the_first_leaf_of_a_cell_is_the_one_that_looking_through_them_finds() {
        let mut seed = 7u64;
        let mut next = |below: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) % below
        };
        let mut first_leaves = FirstLeaves::new(40);
        for _ in 0..2_000 {
            // Few cells, so that many come again, and some far apart.
            let cells: Vec<Cell> = (0..next(41)).map(|_| (next(12) << 20) as Cell).collect();
            first_leaves.clear();
            for (leaf, &cell) in cells.iter().enumerate() {
                let found = cells.iter().position(|&other| other == cell).unwrap();
                assert_eq!(first_leaves.first(cell, leaf as u16), found as u16);
            }
        }
    }

    /// A gate that the layout does not keep has to be one that the
    /// compiler would write nothing for.
    #[test]
    fn a_width_stands_only_for_a_power_of_two_of_the_first_numbers() {
        for bits in 1..=4 {
            assert!(discharged_by_width(u16::MAX >> (16 - (1 << bits))));
        }
        // One number, three numbers, and two that are not the first two.
        for mask in [0b1, 0b111, 0b110, 0b1011, 0] {
            assert!(!discharged_by_width(mask));
        }
    }

    #[test]
    fn compilation_rejects_inconsistent_queries() {
        let mut cs = ConstraintSystem::default();
        let fixed = cs.fixed_column();
        cs.create_gate("fixed", |meta| [meta.query_fixed(fixed)]);
        let shape = InstanceShape::unbounded([]);
        let error = |data: &_| Layout::compile(data, &shape, &BTreeSet::new()).err();
        let mut data = Assembly::new(4, &cs).unwrap().finish(cs.clone());
        assert_eq!(error(&data), None);
        // The gate still queries the column that is now missing.
        data.fixed.pop();
        assert_eq!(error(&data), Some("inconsistent Halo 2 query metadata"));

        // An expression cached from a draft can name a column that the final
        // system lacks.
        let mut draft = cs.clone();
        let foreign = draft.advice_column();
        let mut cached = None;
        draft.create_gate("draft", |meta| {
            cached = Some(meta.query_advice(foreign, Rotation::cur()));
            cached.clone()
        });
        cs.create_gate("cached", |_| cached);
        let data = Assembly::new(4, &cs).unwrap().finish(cs);
        assert_eq!(error(&data), Some("inconsistent Halo 2 query metadata"));
    }
}

#[cfg(test)]
mod elimination_tests {
    use super::*;

    fn cell(index: Cell) -> Expr {
        Expr::Atom(Atom::Cell(index))
    }

    fn product_layout(gates: Vec<Expr>) -> Layout {
        Layout {
            gates: gates.into_iter().map(Gate::from).enumerate().collect(),
            lookups: vec![],
            widths: cells::Widths::new(4),
            narrowed_public: Vec::new(),
            advice_len: 1,
            rows: 1,
            active: 1,
        }
    }

    fn definition() -> Expr {
        Expr::add(
            Expr::scale(cell(0), Fp::from(2)),
            Expr::neg(Expr::mul(cell(1), cell(2))),
        )
    }

    /// What width inference reads from a gate of a shape is what it reads
    /// from the gate's own expression: the small row is kept with the shape
    /// over numbers, and the cells of a gate come in any order. So is its
    /// short form.
    #[test]
    fn a_gate_of_a_shape_gives_the_narrow_row_of_its_expression() {
        let weighted = |cells: &[Cell], weights: &[Fp]| {
            let term = |(&at, &weight): (&Cell, &Fp)| Expr::scale(cell(at), weight);
            let terms = cells.iter().zip(weights).map(term);
            terms.reduce(Expr::add).unwrap()
        };
        let small = [Fp::ONE, -Fp::from(16), Fp::from(256), -Fp::ONE];
        let half = Fp::from(2).invert().unwrap();
        // Cells in an order that is not the order of their first use.
        let cells = [9, 2, 7, 4];
        let boolean = |form: Expr| {
            let rest = Expr::add(Expr::constant(Fp::ONE), Expr::neg(form.clone()));
            Expr::mul(form, rest)
        };
        let many: Vec<Cell> = (0..17).rev().collect();
        let exprs = [
            // A small form, and one with a constant.
            weighted(&cells, &small),
            Expr::add(weighted(&cells, &small), Expr::constant(-Fp::from(3))),
            // A weight that is not small, and one that comes to nothing.
            weighted(&cells, &[Fp::ONE, half, Fp::ONE, Fp::ONE]),
            Expr::add(weighted(&cells, &small), Expr::neg(cell(7))),
            Expr::add(weighted(&cells, &small), Expr::scale(cell(7), -small[2])),
            // More terms than a row has.
            weighted(&many, &[Fp::ONE; 17]),
            // A boolean check, of a small form and of one that is not.
            boolean(weighted(&cells[..2], &small[..2])),
            boolean(weighted(&cells[..2], &[Fp::ONE, half])),
            // Neither a form nor a boolean check.
            Expr::mul(cell(9), cell(2)),
        ];
        let mut rows = [0; 3];
        let mut short = [0; 2];
        for expr in exprs {
            // What a gate gives comes after what was there.
            let row = |gate: &Gate| {
                let mut terms = vec![(99, 7)];
                let head = gate.narrow_row(&mut terms);
                assert_eq!(terms[0], (99, 7));
                assert!(head.is_some() || terms.len() == 1);
                (head, terms)
            };
            let form = |gate: &Gate| {
                let mut terms = vec![(99, Fp::ONE)];
                let has = gate.short_form(&mut terms);
                assert_eq!(terms[0], (99, Fp::ONE));
                assert!(has || terms.len() == 1);
                // As the pass read it from the form of the gate.
                let expected = gate.affine_form().and_then(|(constant, terms)| {
                    let terms = Terms(terms).without_zeros();
                    (constant == Fp::ZERO && terms.len() <= 5).then_some(terms)
                });
                assert_eq!(has.then(|| terms[1..].to_vec()), expected);
                (has, terms)
            };
            let owned = Gate::Owned(expr.clone());
            let (shape, cells) = Shape::of(expr);
            let shaped = Gate::Shaped(Arc::new(shape), cells.into());
            assert_eq!(row(&owned), row(&shaped));
            assert_eq!(form(&owned), form(&shaped));
            match row(&owned).0 {
                None => rows[0] += 1,
                Some((_, false)) => rows[1] += 1,
                Some((_, true)) => rows[2] += 1,
            }
            short[usize::from(form(&owned).0)] += 1;
        }
        // Every kind of answer was compared.
        assert_eq!(rows, [4, 4, 1]);
        assert_eq!(short, [5, 4]);
    }

    #[test]
    fn inlining_preserves_the_public_equation_after_reconstruction() {
        let gates = vec![
            definition(),
            Expr::add(Expr::mul(cell(0), cell(0)), Expr::neg(cell(3))),
        ];
        let mut layout = product_layout(gates.clone());
        layout.eliminate_linear_advice(std::iter::empty(), Inlining::Off);
        assert_eq!(layout.gates.len(), 2);
        layout.eliminate_linear_advice(std::iter::empty(), Inlining::Unfactored);
        assert_eq!(layout.gates.len(), 2);
        layout.eliminate_linear_advice(std::iter::empty(), Inlining::Factored);
        assert_eq!(layout.gates.len(), 1);
        let reduced = &layout.gates[0].1.to_expr();
        reduced.visit_cells(&mut |index| assert_ne!(index, 0));
        for x in 0..4 {
            for y in 0..4 {
                let (x, y) = (Fp::from(x), Fp::from(y));
                let witness = x * y * Fp::from(2).invert().unwrap();
                for delta in [Fp::ZERO, Fp::ONE] {
                    let values = [witness, x, y, witness.square() + delta];
                    let original = gates.iter().all(|gate| evaluate(gate, &values) == Fp::ZERO);
                    assert_eq!(original, delta == Fp::ZERO);
                    assert_eq!(evaluate(reduced, &values) == Fp::ZERO, original);
                }
            }
        }
    }

    #[test]
    fn inlining_preserves_external_bindings_restricted_widths_and_repeated_cells() {
        let mut layout = product_layout(vec![definition(), Expr::mul(cell(0), cell(1))]);
        layout.eliminate_linear_advice([0].into_iter(), Inlining::Factored);
        assert_eq!(layout.gates.len(), 2);
        layout.widths.set(0, 8);
        layout.eliminate_linear_advice(std::iter::empty(), Inlining::Factored);
        assert_eq!(layout.gates.len(), 2);
        layout.widths.set(0, Fp::NUM_BITS as u8);
        layout.lookups.push(Lookup {
            inputs: vec![vec![cell(0)]],
            table: vec![vec![Fp::ZERO]],
            key_positions: vec![],
        });
        layout.eliminate_linear_advice(std::iter::empty(), Inlining::Factored);
        assert_eq!(layout.gates.len(), 2);
        let mut repeated = product_layout(vec![
            Expr::add(cell(0), Expr::mul(cell(0), cell(1))),
            Expr::add(cell(2), Expr::mul(cell(0), cell(3))),
        ]);
        repeated.eliminate_linear_advice(std::iter::empty(), Inlining::Factored);
        assert_eq!(repeated.gates.len(), 2);
    }

    #[test]
    fn inlining_requires_every_use_to_fit_before_rewriting_any_gate() {
        let power = |n| (1..n).fold(cell(0), |acc, _| Expr::mul(acc, cell(0)));
        for (n, remaining) in [(3, 2), (4, 3)] {
            let mut layout =
                product_layout(vec![definition(), Expr::mul(cell(0), cell(1)), power(n)]);
            layout.eliminate_linear_advice(std::iter::empty(), Inlining::Factored);
            assert_eq!(layout.gates.len(), remaining);
            if n == 4 {
                assert_eq!(
                    evaluate(
                        &layout.gates[1].1.to_expr(),
                        &[Fp::ONE, Fp::ONE, Fp::ZERO, Fp::ZERO]
                    ),
                    Fp::ONE
                );
            }
        }
        for (n, remaining) in [(64, 1), (65, 2)] {
            let sum = (1..n).fold(cell(0), |acc, _| Expr::add(acc, cell(0)));
            let mut layout = product_layout(vec![definition(), Expr::mul(sum, cell(1))]);
            layout.eliminate_linear_advice(std::iter::empty(), Inlining::Factored);
            assert_eq!(layout.gates.len(), remaining);
        }
    }

    #[test]
    fn inlining_updates_earlier_gates_after_chained_substitutions() {
        // The first gate checks a² = z. Substituting a = b*x introduces its
        // only use of b, which must then be replaced by x + 1.
        let mut layout = product_layout(vec![
            Expr::add(Expr::mul(cell(0), cell(0)), Expr::neg(cell(3))),
            Expr::add(cell(0), Expr::neg(Expr::mul(cell(1), cell(2)))),
            Expr::add(
                cell(1),
                Expr::neg(Expr::add(cell(2), Expr::constant(Fp::ONE))),
            ),
        ]);
        layout.advice_len = 2;
        layout.eliminate_linear_advice(std::iter::empty(), Inlining::Factored);
        assert_eq!(layout.gates.len(), 1);
        let gate = &layout.gates[0].1.to_expr();
        gate.visit_cells(&mut |i| assert!(i >= 2));
        for x in [Fp::ZERO, Fp::ONE, Fp::from(3)] {
            let z = ((x + Fp::ONE) * x).square();
            for delta in [Fp::ZERO, Fp::ONE] {
                assert_eq!(evaluate(gate, &[Fp::ZERO, Fp::ZERO, x, z + delta]), -delta);
            }
        }
    }

    #[test]
    fn inlining_counts_the_definition_toward_the_twenty_gate_limit() {
        for (total, remaining) in [(20, 19), (21, 21)] {
            let mut gates = vec![definition()];
            gates.extend((1..total).map(|_| Expr::mul(cell(0), cell(3))));
            let mut layout = product_layout(gates);
            layout.eliminate_linear_advice(std::iter::empty(), Inlining::Factored);
            assert_eq!(layout.gates.len(), remaining);
            let mut uses = 0;
            for (_, gate) in &layout.gates {
                let gate = &gate.to_expr();
                gate.visit_cells(&mut |i| uses += usize::from(i == 0));
            }
            assert_eq!(uses, if total == 20 { 0 } else { 21 });
        }
    }

    fn evaluate(expr: &Expr, values: &[Fp]) -> Fp {
        match expr {
            Expr::Atom(Atom::Const(value)) => *value,
            Expr::Atom(Atom::Cell(index)) => values[*index as usize],
            Expr::Neg(value) => -evaluate(value, values),
            Expr::Add(left, right) => evaluate(left, values) + evaluate(right, values),
            Expr::Mul(left, right) => evaluate(left, values) * evaluate(right, values),
            Expr::Scale(weight, value) => *weight * evaluate(value, values),
        }
    }

    #[test]
    fn reconstructs_private_advice_across_product_and_public_checks() {
        let cell = |index| Expr::Atom(Atom::Cell(index));
        let definition = Expr::add(cell(1), Expr::scale(cell(2), Fp::from(2)));
        let full_width = Fp::NUM_BITS as u8;
        let mut layout = Layout {
            // Cell 0 = cell 1 + 2 * cell 2. The public cell 4 is the
            // product of cells 0 and 3. The final equation ties the
            // bounded cell 3 to public cell 5.
            gates: vec![
                (0, Expr::add(cell(0), Expr::neg(definition)).into()),
                (
                    1,
                    Expr::add(Expr::mul(cell(0), cell(3)), Expr::neg(cell(4))).into(),
                ),
                (2, Expr::add(cell(3), Expr::neg(cell(5))).into()),
            ],
            lookups: Vec::new(),
            widths: vec![
                full_width, full_width, full_width, 8, full_width, full_width,
            ]
            .into(),
            narrowed_public: Vec::new(),
            rows: 1,
            active: 1,
            advice_len: 4,
        };
        layout.eliminate_linear_advice([1, 2].into_iter(), Inlining::Off);
        assert_eq!(layout.gates.len(), 2);
        for (_, gate) in &layout.gates {
            let gate = &gate.to_expr();
            gate.visit_cells(&mut |i| assert_ne!(i, 0));
        }
        for left in 0..4 {
            for right in 0..4 {
                let left = Fp::from(left);
                let right = Fp::from(right);
                let factor = Fp::from(7);
                let reconstructed = left + Fp::from(2) * right;
                let mut values = [
                    Fp::ZERO,
                    left,
                    right,
                    factor,
                    reconstructed * factor,
                    factor,
                ];
                assert!(
                    layout
                        .gates
                        .iter()
                        .all(|(_, g)| evaluate(&g.to_expr(), &values) == Fp::ZERO)
                );
                values[4] += Fp::ONE;
                assert!(
                    layout
                        .gates
                        .iter()
                        .any(|(_, g)| evaluate(&g.to_expr(), &values) != Fp::ZERO)
                );
            }
        }
    }
}

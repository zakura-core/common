//! A twisted Edwards curve `-u^2 + v^2 = 1 + d u^2 v^2` whose base field is not the Pallas
//! base field, such as Jubjub.
//!
//! The curve has to have a complete addition law, which it has when `-1` is a square in
//! its field and `d` is not. Then [`Edwards::add`] and [`Edwards::double`] have no
//! exceptional cases. Every [`EdwardsPoint`] is on the curve: one comes from
//! [`Edwards::point`], which checks that, or from an operation on points.
//!
//! A coordinate is a [`ForeignValue`]. It is congruent to the coordinate of the point, and
//! need not be below the modulus. The field has to encode its elements least significant
//! byte first, as that of Jubjub does.
//!
//! A scalar is a list of digits that a binary circuit binds to its bits. A digit selects
//! a point through one cell for each point of the table, of which exactly one holds 1.

use std::array;

use ff::PrimeField;
use halo2_proofs::{
    circuit::{AssignedCell, Layouter, Value},
    plonk::{Advice, Column, ConstraintSystem, Error, Expression, Fixed, Selector},
    poly::Rotation,
};
use num_bigint::BigUint;
use pasta_curves::pallas;

use super::{
    foreign_field::{ForeignFieldConfig, ForeignValue, LIMBS, limb_elements, natural, unsigned},
    rigidity::Witness,
};

type Cell = AssignedCell<pallas::Base, pallas::Base>;

/// The bits of a digit of the scalar of [`Edwards::mul`]. For the 251 bits of a Sapling
/// incoming viewing key, four take fewer congruences than three or five.
pub const VARIABLE_WINDOW: usize = 4;
/// The bits of a digit of [`Edwards::fixed_sum`]. Six are two chunks of a Pedersen hash,
/// and divide the 252 bits of a Jubjub scalar.
pub const FIXED_WINDOW: usize = 6;
const VARIABLE_POINTS: usize = 1 << VARIABLE_WINDOW;
const FIXED_POINTS: usize = 1 << FIXED_WINDOW;
/// The values of an [`EdwardsOperand`].
const COORDINATES: usize = 3;
/// The rows of a selection: a limb of a coordinate to each.
const ROWS: usize = COORDINATES * LIMBS;

/// The integer of a field element.
fn integer<F: PrimeField>(value: &F) -> BigUint {
    BigUint::from_bytes_le(value.to_repr().as_ref())
}

/// A point of the curve.
#[derive(Clone, Debug)]
pub struct EdwardsPoint {
    u: ForeignValue,
    v: ForeignValue,
}

impl EdwardsPoint {
    /// The coordinate `u`.
    pub fn u(&self) -> &ForeignValue {
        &self.u
    }

    /// The coordinate `v`.
    pub fn v(&self) -> &ForeignValue {
        &self.v
    }
}

/// A point `(u, v)` with `d u`, as [`Edwards::add`] takes its second operand.
#[derive(Clone, Debug)]
pub struct EdwardsOperand([ForeignValue; COORDINATES]);

impl EdwardsOperand {
    /// The point.
    fn point(&self) -> EdwardsPoint {
        let [u, v, _] = self.0.clone();
        EdwardsPoint { u, v }
    }

    /// The limbs of each coordinate in turn.
    fn limbs(&self) -> impl Iterator<Item = &Cell> {
        self.0.iter().flat_map(ForeignValue::limbs)
    }
}

/// The points that one digit of [`Edwards::fixed_sum`] selects between, as the rows of
/// the fixed columns of a selection.
#[derive(Clone, Debug)]
pub struct FixedWindow(Box<[[pallas::Base; FIXED_POINTS]; ROWS]>);

impl FixedWindow {
    /// The window whose digit `i` selects `points[i]`, a point `(u, v)` of the curve with
    /// the constant `d`, which has to be that of the chip that takes the window. A digit
    /// past the end selects the identity.
    ///
    /// # Panics
    ///
    /// Panics if a point is not on the curve, or if a digit cannot count the points.
    pub fn new<F: PrimeField>(d: F, points: &[(F, F)]) -> Self {
        assert!(points.len() <= FIXED_POINTS);
        for &(u, v) in points {
            let (uu, vv) = (u.square(), v.square());
            assert!(vv - uu == F::ONE + d * uu * vv, "a point of the curve");
        }
        let mut rows = Box::new([[pallas::Base::zero(); FIXED_POINTS]; ROWS]);
        for index in 0..FIXED_POINTS {
            let (u, v) = points.get(index).copied().unwrap_or((F::ZERO, F::ONE));
            for (coordinate, value) in [u, v, d * u].iter().enumerate() {
                for (limb, element) in limb_elements(&integer(value)).into_iter().enumerate() {
                    rows[coordinate * LIMBS + limb][index] = element;
                }
            }
        }
        Self(rows)
    }

    /// A coordinate of the point that `digit` selects, or zero for what is not a digit.
    fn coordinate(&self, coordinate: usize, digit: usize) -> BigUint {
        let limbs = array::from_fn::<_, LIMBS, _>(|limb| {
            let points = &self.0[coordinate * LIMBS + limb];
            points.get(digit).map(natural).unwrap_or_default()
        });
        unsigned(&limbs)
    }
}

/// Configuration of the chip.
#[derive(Clone, Debug)]
pub struct EdwardsConfig<F> {
    field: ForeignFieldConfig,
    d: F,
    /// The digits that a binary circuit binds, of each width.
    variable_digits: Column<Advice>,
    fixed_digits: Column<Advice>,
    /// On the first row of a selection, the cell of each point. A cell holds one bit.
    one_hot: [Column<Advice>; FIXED_POINTS],
    /// The digit of a selection, on its first row.
    digit: Column<Advice>,
    /// The selected point, and the points of a table in cells or fixed.
    selected: Column<Advice>,
    table: [Column<Advice>; VARIABLE_POINTS],
    points: [Column<Fixed>; FIXED_POINTS],
    select: Selector,
    select_fixed: [Selector; ROWS],
}

impl<F: PrimeField> EdwardsConfig<F> {
    /// Configures the chip for the curve with the constant `d` over the field `F`, with
    /// its own columns.
    ///
    /// # Panics
    ///
    /// Panics if the addition law of the curve is not complete, or if `F` does not encode
    /// its elements least significant byte first.
    pub fn configure(meta: &mut ConstraintSystem<pallas::Base>, d: F) -> Self {
        let complete = (-F::ONE).sqrt().is_some() & d.sqrt().is_none();
        assert!(bool::from(complete), "a complete addition law");
        assert_eq!(integer(&F::ONE), BigUint::from(1u8));
        let field = ForeignFieldConfig::configure(meta, &(integer(&-F::ONE) + 1u8));
        let mut bound = |width| {
            let column = meta.advice_column();
            meta.enable_equality(column);
            meta.require_exact_binary_bindings(column, width, &[]);
            column
        };
        let variable_digits = bound(VARIABLE_WINDOW);
        let fixed_digits = bound(FIXED_WINDOW);
        let one_hot = array::from_fn(|_| {
            let column = meta.advice_column();
            meta.require_advice_width(column, 1);
            column
        });
        let mut copied = || {
            let column = meta.advice_column();
            meta.enable_equality(column);
            column
        };
        let [digit, selected] = array::from_fn(|_| copied());
        let table = array::from_fn(|_| copied());
        let points = array::from_fn(|_| meta.fixed_column());
        let select = meta.selector();
        let select_fixed: [Selector; ROWS] = array::from_fn(|_| meta.selector());

        // Exactly one cell holds 1, the one of the digit.
        let one_of = |cells: &[Expression<pallas::Base>], digit: Expression<pallas::Base>| {
            let count = cells.iter().cloned().reduce(|sum, cell| sum + cell);
            let index = cells
                .iter()
                .enumerate()
                .map(|(index, cell)| cell.clone() * pallas::Base::from(index as u64))
                .reduce(|sum, term| sum + term);
            let one = Expression::Constant(pallas::Base::one());
            [
                count.expect("a point") - one,
                index.expect("a point") - digit,
            ]
        };
        // The selected point is the one of that cell.
        meta.create_gate("select a point of a table", |meta| {
            let q = meta.query_selector(select);
            let cells: Vec<_> = one_hot[..VARIABLE_POINTS]
                .iter()
                .map(|&column| meta.query_advice(column, Rotation::cur()))
                .collect();
            let mut constraints =
                one_of(&cells, meta.query_advice(digit, Rotation::cur())).to_vec();
            for row in 0..ROWS {
                let row = Rotation(row as i32);
                let point = cells
                    .iter()
                    .zip(table)
                    .map(|(cell, column)| cell.clone() * meta.query_advice(column, row))
                    .reduce(|sum, term| sum + term);
                constraints.push(meta.query_advice(selected, row) - point.expect("a point"));
            }
            constraints
                .into_iter()
                .map(move |constraint| q.clone() * constraint)
        });
        // A fixed column is read on the row of its gate, so each row of a selection has a
        // gate of its own, which reads the cells of the points on the first row.
        for (row, &selector) in select_fixed.iter().enumerate() {
            meta.create_gate("select a fixed point", |meta| {
                let q = meta.query_selector(selector);
                let cells: Vec<_> = one_hot
                    .iter()
                    .map(|&column| meta.query_advice(column, Rotation(-(row as i32))))
                    .collect();
                let point = cells
                    .iter()
                    .zip(points)
                    .map(|(cell, column)| meta.query_fixed(column) * cell.clone())
                    .reduce(|sum, term| sum + term);
                let selected = meta.query_advice(selected, Rotation::cur());
                let mut constraints = vec![selected - point.expect("a point")];
                if row == 0 {
                    constraints.extend(one_of(&cells, meta.query_advice(digit, Rotation::cur())));
                }
                constraints
                    .into_iter()
                    .map(move |constraint| q.clone() * constraint)
            });
        }

        Self {
            field,
            d,
            variable_digits,
            fixed_digits,
            one_hot,
            digit,
            selected,
            table,
            points,
            select,
            select_fixed,
        }
    }

    /// Assign the constants of the chip.
    pub fn load(&self, mut layouter: impl Layouter<pallas::Base>) -> Result<Edwards<F>, Error> {
        let mut constant = |value: F| {
            self.field
                .constant(layouter.namespace(|| "curve constant"), &integer(&value))
        };
        let zero = constant(F::ZERO)?;
        Ok(Edwards {
            d: constant(self.d)?,
            identity: EdwardsOperand([zero.clone(), constant(F::ONE)?, zero]),
            config: self.clone(),
        })
    }
}

/// The chip, with its constants.
#[derive(Clone, Debug)]
pub struct Edwards<F> {
    config: EdwardsConfig<F>,
    d: ForeignValue,
    identity: EdwardsOperand,
}

impl<F: PrimeField> Edwards<F> {
    /// The field element that a value is congruent to.
    fn read(&self, value: &ForeignValue) -> Value<F> {
        value.integer().map(|integer| {
            let mut repr = F::Repr::default();
            let bytes = (integer % self.config.field.modulus()).to_bytes_le();
            repr.as_mut()[..bytes.len()].copy_from_slice(&bytes);
            F::from_repr(repr).expect("reduced")
        })
    }

    /// Witness values that congruences go on to define.
    fn witness<const N: usize>(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        values: Value<[F; N]>,
    ) -> Result<[ForeignValue; N], Error> {
        let mut witnessed = Vec::with_capacity(N);
        for value in values.transpose_array() {
            let value = value.map(|value| integer(&value));
            witnessed.push(
                self.config
                    .field
                    .witness(layouter.namespace(|| "value"), value)?,
            );
        }
        Ok(witnessed.try_into().expect("as many values"))
    }

    /// Witness a coordinate that nothing else constrains.
    pub fn coordinate(
        &self,
        layouter: impl Layouter<pallas::Base>,
        value: Value<F>,
    ) -> Result<ForeignValue, Error> {
        let value = value.map(|value| integer(&value));
        self.config.field.witness(layouter, value)
    }

    /// Witness a coordinate in a region named `region`, whose four cells a binary circuit
    /// has to bind, in order, to the bits that [`LIMB_WIDTHS`] counts. That circuit also
    /// has to check that the coordinate is below the modulus.
    ///
    /// [`LIMB_WIDTHS`]: super::foreign_field::LIMB_WIDTHS
    pub fn bound_coordinate(
        &self,
        layouter: impl Layouter<pallas::Base>,
        region: &'static str,
        value: Value<F>,
    ) -> Result<ForeignValue, Error> {
        let value = value.map(|value| integer(&value));
        self.config.field.witness_bound(layouter, region, value)
    }

    /// Give a binary circuit the field element of a coordinate, as
    /// [`Self::bound_coordinate`] gives one. That circuit has to check, as there, that
    /// what it is given is below the modulus.
    pub fn canonical(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        region: &'static str,
        value: &ForeignValue,
    ) -> Result<(), Error> {
        let canonical =
            self.bound_coordinate(layouter.namespace(|| "canonical"), region, self.read(value))?;
        self.config
            .field
            .congruent(layouter.namespace(|| "congruent"), value, &canonical)
    }

    /// Constrain a coordinate to be nonzero.
    pub fn nonzero(
        &self,
        layouter: impl Layouter<pallas::Base>,
        value: &ForeignValue,
    ) -> Result<(), Error> {
        self.config.field.nonzero(layouter, value)
    }

    /// The point `(u, v)`, which is checked to be on the curve.
    pub fn point(
        &self,
        layouter: impl Layouter<pallas::Base>,
        u: ForeignValue,
        v: ForeignValue,
    ) -> Result<EdwardsPoint, Error> {
        let d = self.config.d;
        let products = self
            .read(&u)
            .zip(self.read(&v))
            .map(|(u, v)| [u * v, d * u * v]);
        self.assign_point(layouter, u, v, products)
    }

    /// Lay out [`Self::point`] with the `u v` and the `d u v` that the prover gives.
    fn assign_point(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        u: ForeignValue,
        v: ForeignValue,
        products: Value<[F; 2]>,
    ) -> Result<EdwardsPoint, Error> {
        let field = &self.config.field;
        let [uv, duv] = self.witness(layouter.namespace(|| "products"), products)?;
        field.constrain(
            layouter.namespace(|| "u v"),
            &[(1, &u, &v)],
            &[(-1, &uv)],
            0,
        )?;
        field.constrain(
            layouter.namespace(|| "d u v"),
            &[(1, &self.d, &uv)],
            &[(-1, &duv)],
            0,
        )?;
        field.constrain(
            layouter.namespace(|| "curve equation"),
            &[(1, &v, &v), (-1, &u, &u), (-1, &duv, &uv)],
            &[],
            -1,
        )?;
        Ok(EdwardsPoint { u, v })
    }

    /// The double of a point.
    pub fn double(
        &self,
        layouter: impl Layouter<pallas::Base>,
        point: &EdwardsPoint,
    ) -> Result<EdwardsPoint, Error> {
        let EdwardsPoint { u, v } = point;
        // On the curve, `w = v^2 - u^2` is `1 + d u^2 v^2`, one denominator of the
        // doubling, and the other is `2 - w`. Neither is zero.
        let values = self.read(u).zip(self.read(v)).map(|(u, v)| {
            let w = v.square() - u.square();
            let invert = |value: F| value.invert().unwrap_or(F::ZERO);
            let sum = v.square() + u.square();
            [
                w,
                u.double() * v * invert(w),
                sum * invert(F::ONE.double() - w),
            ]
        });
        self.assign_double(layouter, point, values)
    }

    /// Lay out [`Self::double`] with the `w` and the coordinates that the prover gives.
    fn assign_double(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        point: &EdwardsPoint,
        values: Value<[F; 3]>,
    ) -> Result<EdwardsPoint, Error> {
        let field = &self.config.field;
        let EdwardsPoint { u, v } = point;
        let [w, u3, v3] = self.witness(layouter.namespace(|| "double"), values)?;
        field.constrain(
            layouter.namespace(|| "w"),
            &[(-1, v, v), (1, u, u)],
            &[(1, &w)],
            0,
        )?;
        field.constrain(
            layouter.namespace(|| "u"),
            &[(1, &u3, &w), (-2, u, v)],
            &[],
            0,
        )?;
        field.constrain(
            layouter.namespace(|| "v"),
            &[(-1, &v3, &w), (-1, v, v), (-1, u, u)],
            &[(2, &v3)],
            0,
        )?;
        Ok(EdwardsPoint { u: u3, v: v3 })
    }

    /// A point as the second operand of an addition.
    pub fn operand(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        point: &EdwardsPoint,
    ) -> Result<EdwardsOperand, Error> {
        let d = self.config.d;
        let du = self.read(&point.u).map(|u| [d * u]);
        let [du] = self.witness(layouter.namespace(|| "d u"), du)?;
        self.config.field.constrain(
            layouter.namespace(|| "d u"),
            &[(1, &self.d, &point.u)],
            &[(-1, &du)],
            0,
        )?;
        Ok(EdwardsOperand([point.u.clone(), point.v.clone(), du]))
    }

    /// The sum of two points.
    pub fn add(
        &self,
        layouter: impl Layouter<pallas::Base>,
        left: &EdwardsPoint,
        right: &EdwardsOperand,
    ) -> Result<EdwardsPoint, Error> {
        let EdwardsPoint { u: u1, v: v1 } = left;
        let [u2, v2, du2] = &right.0;
        let operands = [u1, v1, u2, v2, du2].map(|value| self.read(value));
        let values = Value::<Vec<F>>::from_iter(operands).map(|operands| {
            let [u1, v1, u2, v2, du2] = operands[..] else {
                unreachable!("five operands");
            };
            // The law is complete, so neither denominator is zero.
            let invert = |value: F| value.invert().unwrap_or(F::ZERO);
            let (x, y) = (u1 * du2, v1 * v2);
            let c = x * y;
            let u3 = (u1 * v2 + v1 * u2) * invert(F::ONE + c);
            let v3 = (y + u1 * u2) * invert(F::ONE - c);
            [x, y, c, u3, v3]
        });
        self.assign_sum(layouter, left, right, values)
    }

    /// Lay out [`Self::add`] with the products and the coordinates that the prover gives.
    fn assign_sum(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        left: &EdwardsPoint,
        right: &EdwardsOperand,
        values: Value<[F; 5]>,
    ) -> Result<EdwardsPoint, Error> {
        let field = &self.config.field;
        let EdwardsPoint { u: u1, v: v1 } = left;
        let [u2, v2, du2] = &right.0;
        let [x, y, c, u3, v3] = self.witness(layouter.namespace(|| "add"), values)?;
        field.constrain(layouter.namespace(|| "x"), &[(1, u1, du2)], &[(-1, &x)], 0)?;
        field.constrain(layouter.namespace(|| "y"), &[(1, v1, v2)], &[(-1, &y)], 0)?;
        field.constrain(layouter.namespace(|| "c"), &[(1, &x, &y)], &[(-1, &c)], 0)?;
        field.constrain(
            layouter.namespace(|| "u"),
            &[(1, &u3, &c), (-1, u1, v2), (-1, v1, u2)],
            &[(1, &u3)],
            0,
        )?;
        field.constrain(
            layouter.namespace(|| "v"),
            &[(-1, &v3, &c), (-1, u1, u2)],
            &[(1, &v3), (-1, &y)],
            0,
        )?;
        Ok(EdwardsPoint { u: u3, v: v3 })
    }

    /// Witness `count` digits in `column`, in a region named `region`.
    fn digits(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        region: &'static str,
        column: Column<Advice>,
        count: usize,
        digits: Value<Vec<u8>>,
    ) -> Result<Vec<Cell>, Error> {
        layouter.assign_region(
            || region,
            |mut region| {
                (0..count)
                    .map(|row| {
                        let digit = || {
                            digits.as_ref().map(|digits| {
                                pallas::Base::from(u64::from(digits.get(row).copied().unwrap_or(0)))
                            })
                        };
                        region.witness(|| "digit", column, row, digit)
                    })
                    .collect()
            },
        )
    }

    /// Witness `count` digits of [`VARIABLE_WINDOW`] bits in a region named `region`. A
    /// binary circuit has to bind each cell, in order, to the bits of its digit.
    pub fn variable_digits(
        &self,
        layouter: impl Layouter<pallas::Base>,
        region: &'static str,
        count: usize,
        digits: Value<Vec<u8>>,
    ) -> Result<Vec<Cell>, Error> {
        self.digits(layouter, region, self.config.variable_digits, count, digits)
    }

    /// Witness `count` digits of [`FIXED_WINDOW`] bits, as [`Self::variable_digits`] does.
    pub fn fixed_digits(
        &self,
        layouter: impl Layouter<pallas::Base>,
        region: &'static str,
        count: usize,
        digits: Value<Vec<u8>>,
    ) -> Result<Vec<Cell>, Error> {
        self.digits(layouter, region, self.config.fixed_digits, count, digits)
    }

    /// Select the point of `digit` among `points`, whose coordinates are
    /// `coordinate(index, digit)`. `assign` enables the gates of the selection and places
    /// its table.
    fn select(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        digit: &Cell,
        points: usize,
        coordinate: impl Fn(usize, usize) -> Value<BigUint>,
        assign: impl Fn(&mut halo2_proofs::circuit::Region<'_, pallas::Base>) -> Result<(), Error>,
    ) -> Result<EdwardsOperand, Error> {
        let config = &self.config;
        // A digit is below 2^6.
        let index = digit.value().map(|digit| usize::from(digit.to_repr()[0]));
        let mut selected = Vec::with_capacity(COORDINATES);
        for coordinates in 0..COORDINATES {
            let value = index.and_then(|index| coordinate(coordinates, index));
            selected.push(
                config
                    .field
                    .witness(layouter.namespace(|| "selected"), value)?,
            );
        }
        let selected = EdwardsOperand(selected.try_into().expect("three coordinates"));
        layouter.assign_region(
            || "select a point",
            |mut region| {
                digit.copy_advice(|| "digit", &mut region, config.digit, 0)?;
                for (point, &column) in config.one_hot[..points].iter().enumerate() {
                    let bit = || index.map(|index| pallas::Base::from(index == point));
                    region.witness(|| "selects this point", column, 0, bit)?;
                }
                for (row, limb) in selected.limbs().enumerate() {
                    limb.copy_advice(|| "selected", &mut region, config.selected, row)?;
                }
                assign(&mut region)
            },
        )?;
        Ok(selected)
    }

    /// The product of a point by the scalar with the given digits of [`VARIABLE_WINDOW`]
    /// bits, least significant first.
    pub fn mul(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        base: &EdwardsPoint,
        digits: &[Cell],
    ) -> Result<EdwardsPoint, Error> {
        // The multiples of the base by each digit, from doubles where there is one.
        let operand = self.operand(layouter.namespace(|| "base"), base)?;
        let mut table = vec![self.identity.clone(), operand.clone()];
        let mut multiples = vec![base.clone()];
        for multiple in 2..VARIABLE_POINTS {
            let mut layouter = layouter.namespace(|| format!("multiple {multiple}"));
            let point = if multiple % 2 == 0 {
                self.double(
                    layouter.namespace(|| "double"),
                    &multiples[multiple / 2 - 1],
                )?
            } else {
                self.add(
                    layouter.namespace(|| "add"),
                    &multiples[multiple - 2],
                    &operand,
                )?
            };
            table.push(self.operand(layouter.namespace(|| "operand"), &point)?);
            multiples.push(point);
        }

        let mut digits = digits.iter().rev();
        let first = digits.next().ok_or(Error::Synthesis)?;
        let first = self.select_multiple(layouter.namespace(|| "first digit"), &table, first)?;
        let mut sum = first.point();
        for digit in digits {
            for _ in 0..VARIABLE_WINDOW {
                sum = self.double(layouter.namespace(|| "double"), &sum)?;
            }
            let term = self.select_multiple(layouter.namespace(|| "digit"), &table, digit)?;
            sum = self.add(layouter.namespace(|| "add"), &sum, &term)?;
        }
        Ok(sum)
    }

    /// Select the point of `digit` in a table of witnessed points.
    fn select_multiple(
        &self,
        layouter: impl Layouter<pallas::Base>,
        table: &[EdwardsOperand],
        digit: &Cell,
    ) -> Result<EdwardsOperand, Error> {
        let config = &self.config;
        self.select(
            layouter,
            digit,
            VARIABLE_POINTS,
            |coordinate, digit| match table.get(digit) {
                Some(point) => point.0[coordinate].integer(),
                None => Value::known(BigUint::default()),
            },
            |region| {
                config.select.enable(region, 0)?;
                for (point, &column) in table.iter().zip(&config.table) {
                    for (row, limb) in point.limbs().enumerate() {
                        limb.copy_advice(|| "table", region, column, row)?;
                    }
                }
                Ok(())
            },
        )
    }

    /// The sum of the points that each digit, of [`FIXED_WINDOW`] bits, selects from its
    /// window.
    pub fn fixed_sum(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        windows: &[FixedWindow],
        digits: &[Cell],
    ) -> Result<EdwardsPoint, Error> {
        let config = &self.config;
        if windows.len() != digits.len() {
            return Err(Error::Synthesis);
        }
        let mut sum: Option<EdwardsPoint> = None;
        for (window, digit) in windows.iter().zip(digits) {
            let term = self.select(
                layouter.namespace(|| "window"),
                digit,
                FIXED_POINTS,
                |coordinate, digit| Value::known(window.coordinate(coordinate, digit)),
                |region| {
                    for (row, points) in window.0.iter().enumerate() {
                        config.select_fixed[row].enable(region, row)?;
                        for (&column, &point) in config.points.iter().zip(points) {
                            region.assign_fixed(|| "point", column, row, || Value::known(point))?;
                        }
                    }
                    Ok(())
                },
            )?;
            sum = Some(match sum {
                Some(sum) => self.add(layouter.namespace(|| "add"), &sum, &term)?,
                None => term.point(),
            });
        }
        sum.ok_or(Error::Synthesis)
    }
}

#[cfg(test)]
mod tests {
    use ff::Field;
    use group::{Curve, Group};
    use halo2_proofs::{
        circuit::SimpleFloorPlanner,
        dev::{FailureLocation, MockProver, VerifyFailure},
        plonk::Circuit,
    };
    use hinoki::{
        BinaryCircuitBuilder, CircuitLayout, HinokiKey, InstanceShape, InstanceValue,
        OpeningProfile,
    };
    use jubjub::{AffinePoint, ExtendedPoint, Fq, Fr};

    use super::*;

    const ROW_LOG: u32 = 16;
    const PROFILE: OpeningProfile<'static> = OpeningProfile {
        ladder: "beep-mask-pallas-compact:6-8~14-10",
        recursive_k: 3,
        query_grinding: 18,
        row_log: Some(16),
        final_log: 0,
        fold_raise: 0,
    };
    const VARIABLE_REGION: &str = "variable digits";
    const FIXED_REGION: &str = "fixed digits";
    /// What Hinoki's prover answers for a cell that does not fit its column.
    const TOO_WIDE: &str = "Pallas witness exceeds its packed width";

    fn d() -> Fq {
        -(Fq::from(10240) * Fq::from(10241).invert().unwrap())
    }

    /// A point of the curve that is not in its subgroup of prime order, and whose order
    /// is above the cofactor, so that every digit of a scalar counts.
    fn base() -> AffinePoint {
        (0u8..)
            .find_map(|byte| {
                let point = AffinePoint::from_bytes([byte; 32]).into_option()?;
                (!bool::from(point.is_torsion_free() | point.is_small_order())).then_some(point)
            })
            .unwrap()
    }

    /// The scalar with the given digits, least significant first.
    fn scalar(digits: &[u8], window: usize) -> Fr {
        let radix = Fr::from(1 << window);
        digits.iter().rev().fold(Fr::ZERO, |sum, &digit| {
            sum * radix + Fr::from(u64::from(digit))
        })
    }

    /// The windows of a multiplication of the generator by a scalar of `count` digits.
    fn windows(count: usize) -> Vec<FixedWindow> {
        let mut base = ExtendedPoint::generator();
        (0..count)
            .map(|_| {
                let mut points = Vec::with_capacity(FIXED_POINTS);
                let mut point = ExtendedPoint::identity();
                for _ in 0..FIXED_POINTS {
                    let affine = point.to_affine();
                    points.push((affine.get_u(), affine.get_v()));
                    point += base;
                }
                base = point;
                FixedWindow::new(d(), &points)
            })
            .collect()
    }

    /// Checks that `[variable] base() + [fixed] generator` is `expected`.
    #[derive(Clone)]
    struct Multiply {
        variable: Vec<u8>,
        fixed: Vec<u8>,
        expected: AffinePoint,
        known: bool,
    }

    impl Multiply {
        fn new(variable: &[u8], fixed: &[u8]) -> Self {
            let expected = ExtendedPoint::from(base()) * scalar(variable, VARIABLE_WINDOW)
                + ExtendedPoint::generator() * scalar(fixed, FIXED_WINDOW);
            Self {
                variable: variable.to_vec(),
                fixed: fixed.to_vec(),
                expected: expected.to_affine(),
                known: true,
            }
        }

        fn known<T>(&self, value: T) -> Value<T> {
            if self.known {
                Value::known(value)
            } else {
                Value::unknown()
            }
        }
    }

    impl Circuit<pallas::Base> for Multiply {
        type Config = EdwardsConfig<Fq>;
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self {
                known: false,
                ..self.clone()
            }
        }

        fn configure(meta: &mut ConstraintSystem<pallas::Base>) -> Self::Config {
            EdwardsConfig::configure(meta, d())
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<pallas::Base>,
        ) -> Result<(), Error> {
            let edwards = config.load(layouter.namespace(|| "constants"))?;
            let field = &config.field;
            let mut coordinate = |value: Fq| {
                edwards.coordinate(layouter.namespace(|| "coordinate"), self.known(value))
            };
            let (u, v) = (coordinate(base().get_u())?, coordinate(base().get_v())?);
            let base = edwards.point(layouter.namespace(|| "base"), u, v)?;
            let digits = edwards.variable_digits(
                layouter.namespace(|| "variable digits"),
                VARIABLE_REGION,
                self.variable.len(),
                self.known(self.variable.clone()),
            )?;
            let product = edwards.mul(layouter.namespace(|| "product"), &base, &digits)?;
            let digits = edwards.fixed_digits(
                layouter.namespace(|| "fixed digits"),
                FIXED_REGION,
                self.fixed.len(),
                self.known(self.fixed.clone()),
            )?;
            let fixed = edwards.fixed_sum(
                layouter.namespace(|| "fixed sum"),
                &windows(self.fixed.len()),
                &digits,
            )?;
            let fixed = edwards.operand(layouter.namespace(|| "operand"), &fixed)?;
            let sum = edwards.add(layouter.namespace(|| "sum"), &product, &fixed)?;
            for (value, expected) in [
                (sum.u(), self.expected.get_u()),
                (sum.v(), self.expected.get_v()),
            ] {
                let expected =
                    field.constant(layouter.namespace(|| "expected"), &integer(&expected))?;
                field.congruent(layouter.namespace(|| "as expected"), value, &expected)?;
            }
            Ok(())
        }
    }

    /// A selection in the first window of the generator whose cells hold 1 for two points
    /// and -1 for a third. Their indices add up to the digit, and the selected limbs are
    /// those of the first two points less those of the third, which all stay in their
    /// widths. The gates hold for it, and it is no point of the curve.
    #[derive(Clone)]
    struct SignedSelection {
        known: bool,
    }

    impl SignedSelection {
        const ADDED: [usize; 2] = [2, 11];
        const TAKEN: usize = 4;
        const DIGIT: u8 = 9;

        fn known<T>(&self, value: T) -> Value<T> {
            if self.known {
                Value::known(value)
            } else {
                Value::unknown()
            }
        }
    }

    impl Circuit<pallas::Base> for SignedSelection {
        type Config = EdwardsConfig<Fq>;
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self { known: false }
        }

        fn configure(meta: &mut ConstraintSystem<pallas::Base>) -> Self::Config {
            EdwardsConfig::configure(meta, d())
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<pallas::Base>,
        ) -> Result<(), Error> {
            let edwards = config.load(layouter.namespace(|| "constants"))?;
            let digits = edwards.fixed_digits(
                layouter.namespace(|| "digit"),
                FIXED_REGION,
                1,
                self.known(vec![Self::DIGIT]),
            )?;
            let window = &windows(1)[0];
            let mut selected = Vec::with_capacity(COORDINATES);
            for coordinate in 0..COORDINATES {
                let [a, b] = Self::ADDED.map(|point| window.coordinate(coordinate, point));
                let value = a + b - window.coordinate(coordinate, Self::TAKEN);
                let layouter = layouter.namespace(|| "selected");
                selected.push(config.field.witness(layouter, self.known(value))?);
            }
            // The cells of `Edwards::select`, as a prover fills them.
            layouter.assign_region(
                || "select a point",
                |mut region| {
                    digits[0].copy_advice(|| "digit", &mut region, config.digit, 0)?;
                    for (point, &column) in config.one_hot.iter().enumerate() {
                        let cell = if Self::ADDED.contains(&point) {
                            pallas::Base::ONE
                        } else if point == Self::TAKEN {
                            -pallas::Base::ONE
                        } else {
                            pallas::Base::ZERO
                        };
                        region.assign_advice(|| "cell", column, 0, || self.known(cell))?;
                    }
                    for (row, limb) in selected.iter().flat_map(ForeignValue::limbs).enumerate() {
                        limb.copy_advice(|| "selected", &mut region, config.selected, row)?;
                    }
                    for (row, points) in window.0.iter().enumerate() {
                        config.select_fixed[row].enable(&mut region, row)?;
                        for (&column, &point) in config.points.iter().zip(points) {
                            region.assign_fixed(|| "point", column, row, || Value::known(point))?;
                        }
                    }
                    Ok(())
                },
            )
        }
    }

    /// The key of a circuit that witnesses the digits of `variable` and of `fixed`, with
    /// the bits of those digits as a binary circuit binds them.
    fn key<C: Circuit<pallas::Base>>(
        circuit: &C,
        variable: &[u8],
        fixed: &[u8],
    ) -> (HinokiKey, Vec<bool>) {
        let mut cells = [Vec::new(), Vec::new()];
        CircuitLayout::from_circuit(ROW_LOG, circuit, |_, name, cell| match name {
            VARIABLE_REGION => cells[0].push(cell),
            FIXED_REGION => cells[1].push(cell),
            _ => {}
        })
        .unwrap();
        let mut binary = BinaryCircuitBuilder::new();
        let mut inputs = Vec::new();
        for ((cells, width), digits) in cells
            .iter()
            .zip([VARIABLE_WINDOW, FIXED_WINDOW])
            .zip([variable, fixed])
        {
            assert_eq!(cells.len(), digits.len());
            for (&cell, digit) in cells.iter().zip(digits) {
                let bits: Vec<_> = (0..width).map(|_| binary.input().unwrap()).collect();
                binary.bind(cell, &bits).unwrap();
                inputs.extend((0..width).map(|bit| digit >> bit & 1 == 1));
            }
        }
        let key = HinokiKey::from_circuit_with_separated_binary(
            ROW_LOG,
            circuit,
            b"edwards test",
            InstanceShape::new([[InstanceValue::Field; 0]; 0]),
            binary.build().unwrap(),
            PROFILE,
        )
        .unwrap();
        (key, inputs)
    }

    #[test]
    #[should_panic(expected = "a point of the curve")]
    fn a_window_takes_points_of_the_curve() {
        FixedWindow::new(d(), &[(Fq::ONE, Fq::ONE)]);
    }

    #[test]
    #[should_panic(expected = "a complete addition law")]
    fn a_curve_without_a_complete_addition_law_is_refused() {
        EdwardsConfig::configure(&mut ConstraintSystem::default(), Fq::from(4));
    }

    #[test]
    fn products_agree_with_jubjub() {
        let circuit = Multiply::new(&[11, 0, 15, 6], &[63, 0, 17]);
        MockProver::run(12, &circuit, vec![])
            .unwrap()
            .assert_satisfied();
        let wrong = Multiply {
            expected: (ExtendedPoint::from(circuit.expected) + ExtendedPoint::generator())
                .to_affine(),
            ..circuit
        };
        assert!(
            MockProver::run(12, &wrong, vec![])
                .unwrap()
                .verify()
                .is_err()
        );
    }

    /// A lie about one cell shows that something pins the cell. It does not show that each
    /// equation is needed, since another may refuse the same lie, as the comparison with
    /// the expected point does for every value before it. The forged selections and steps
    /// below show that.
    #[cfg(feature = "test-rigidity")]
    #[test]
    fn every_witness_is_pinned() {
        use crate::utilities::hinoki::rigidity;

        let circuit = Multiply::new(&[9, 6], &[5, 44]);
        let run = || MockProver::run(11, &circuit, vec![]).unwrap();
        let (prover, sites) = rigidity::sites(run);
        prover.assert_satisfied();
        // Each thread tells its own lies.
        let threads = std::thread::available_parallelism().map_or(1, usize::from);
        std::thread::scope(|scope| {
            for thread in 0..threads {
                let (run, count) = (&run, sites.len());
                scope.spawn(move || {
                    for index in (thread..count).step_by(threads) {
                        assert!(rigidity::lie(index, run).0.verify().is_err(), "{index}");
                    }
                });
            }
        });
    }

    #[test]
    fn hinoki_proves_products() {
        let circuit = Multiply::new(&[11, 0, 15, 6], &[63, 0, 17]);
        let (key, inputs) = key(&circuit, &circuit.variable, &circuit.fixed);
        let proof = key
            .prove_circuit_with_binary(&circuit, &[], &inputs)
            .unwrap();
        assert!(key.verify(&[], &proof));

        // The same digits do not give another product.
        let wrong = Multiply {
            fixed: vec![62, 0, 17],
            ..circuit.clone()
        };
        let wrong = Multiply {
            expected: Multiply::new(&wrong.variable, &wrong.fixed).expected,
            ..circuit
        };
        let proof = key.prove_circuit_with_binary(&wrong, &[], &inputs);
        assert!(!proof.is_ok_and(|proof| key.verify(&[], &proof)));
    }

    /// The gates take the cell of a point for a bit, and only the width of its column
    /// makes it one. [`MockProver`] accepts cells that hold 1, 1 and -1.
    #[test]
    fn hinoki_rejects_a_selection_of_several_points() {
        let circuit = SignedSelection { known: true };
        MockProver::run(8, &circuit, vec![])
            .unwrap()
            .assert_satisfied();
        let (key, inputs) = key(&circuit, &[], &[SignedSelection::DIGIT]);
        let refusal = key.prove_circuit_with_binary(&circuit, &[], &inputs).err();
        assert_eq!(refusal, Some(hinoki::ProveError::Failed(TOO_WIDE.into())));
    }

    /// The points that a digit selects between, each as `(u, v, d u)`: the multiples of
    /// [`base`] that the table of a multiplication holds, or otherwise the points of the
    /// first window of the generator.
    fn choices(table: bool) -> Vec<[BigUint; COORDINATES]> {
        let (count, step) = if table {
            (VARIABLE_POINTS, ExtendedPoint::from(base()))
        } else {
            (FIXED_POINTS, ExtendedPoint::generator())
        };
        let mut point = ExtendedPoint::identity();
        (0..count)
            .map(|_| {
                let affine = point.to_affine();
                point += step;
                [affine.get_u(), affine.get_v(), d() * affine.get_u()].map(|value| integer(&value))
            })
            .collect()
    }

    /// A selection among [`choices`] with the cells as a prover fills them: the points
    /// whose cell holds 1, and the selected coordinates.
    #[derive(Clone)]
    struct Selection {
        table: bool,
        digit: u8,
        cells: Vec<usize>,
        selected: [BigUint; COORDINATES],
    }

    impl Circuit<pallas::Base> for Selection {
        type Config = EdwardsConfig<Fq>;
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            self.clone()
        }

        fn configure(meta: &mut ConstraintSystem<pallas::Base>) -> Self::Config {
            EdwardsConfig::configure(meta, d())
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<pallas::Base>,
        ) -> Result<(), Error> {
            let edwards = config.load(layouter.namespace(|| "constants"))?;
            let digit = Value::known(vec![self.digit]);
            let digits = if self.table {
                edwards.variable_digits(layouter.namespace(|| "digit"), VARIABLE_REGION, 1, digit)
            } else {
                edwards.fixed_digits(layouter.namespace(|| "digit"), FIXED_REGION, 1, digit)
            }?;
            // The table of a multiplication holds witnessed points. Fixed ones do here.
            let mut table = Vec::new();
            for coordinate in choices(true).iter().flatten().filter(|_| self.table) {
                let layouter = layouter.namespace(|| "table");
                table.push(config.field.constant(layouter, coordinate)?);
            }
            let window = &windows(1)[0];
            let mut selected = Vec::with_capacity(COORDINATES);
            for value in &self.selected {
                let layouter = layouter.namespace(|| "selected");
                selected.push(
                    config
                        .field
                        .witness(layouter, Value::known(value.clone()))?,
                );
            }
            let points = if self.table {
                VARIABLE_POINTS
            } else {
                FIXED_POINTS
            };
            // The cells of `Edwards::select`, as a prover fills them.
            layouter.assign_region(
                || "select a point",
                |mut region| {
                    digits[0].copy_advice(|| "digit", &mut region, config.digit, 0)?;
                    for (point, &column) in config.one_hot[..points].iter().enumerate() {
                        let cell = pallas::Base::from(self.cells.contains(&point));
                        region.assign_advice(|| "cell", column, 0, || Value::known(cell))?;
                    }
                    for (row, limb) in selected.iter().flat_map(ForeignValue::limbs).enumerate() {
                        limb.copy_advice(|| "selected", &mut region, config.selected, row)?;
                    }
                    if self.table {
                        config.select.enable(&mut region, 0)?;
                        for (point, &column) in table.chunks(COORDINATES).zip(&config.table) {
                            let limbs = point.iter().flat_map(ForeignValue::limbs);
                            for (row, limb) in limbs.enumerate() {
                                limb.copy_advice(|| "table", &mut region, column, row)?;
                            }
                        }
                        return Ok(());
                    }
                    for (row, points) in window.0.iter().enumerate() {
                        config.select_fixed[row].enable(&mut region, row)?;
                        for (&column, &point) in config.points.iter().zip(points) {
                            region.assign_fixed(|| "point", column, row, || Value::known(point))?;
                        }
                    }
                    Ok(())
                },
            )
        }
    }

    /// The cells of these selections are bits, so the width of their column refuses none
    /// of them. Each is refused by one equation alone, in the table of a multiplication
    /// and in a fixed window:
    ///
    /// - The cells of the identity and of the digit both hold 1. Their indices add up to
    ///   the digit, and the selected limbs are those of the two points added, `(u, v + 1,
    ///   d u)`, which is no point of the curve. Only the count of the cells is off.
    /// - The cell and the limbs of another digit's point. Only the index is off, and
    ///   without it the scalar would not decide what is selected.
    #[test]
    fn hinoki_rejects_a_selection_that_one_equation_refuses() {
        const DIGIT: usize = 11;
        const OTHER: usize = 6;
        for table in [true, false] {
            let choices = choices(table);
            let digit = &choices[DIGIT];
            // The identity is the point of digit 0, with limbs 0, 1 and 0.
            let both = array::from_fn(|coordinate| &digit[coordinate] + &choices[0][coordinate]);
            let selection = |cells: &[usize], selected: &[BigUint; COORDINATES]| Selection {
                table,
                digit: DIGIT as u8,
                cells: cells.to_vec(),
                selected: selected.clone(),
            };
            let honest = selection(&[DIGIT], digit);
            let digits = [DIGIT as u8];
            let (key, inputs) = if table {
                key(&honest, &digits, &[])
            } else {
                key(&honest, &[], &digits)
            };
            let proves = |circuit: &Selection| {
                let proof = key.prove_circuit_with_binary(circuit, &[], &inputs);
                proof.is_ok_and(|proof| key.verify(&[], &proof))
            };
            assert!(proves(&honest));

            // The gate that reads the cells, and its equation for their count. The one for
            // their index follows it.
            let (gate, count) = if table {
                ((1, "select a point of a table"), 0)
            } else {
                ((2, "select a fixed point"), 1)
            };
            for (forged, equation) in [
                (selection(&[0, DIGIT], &both), count),
                (selection(&[OTHER], &choices[OTHER]), count + 1),
            ] {
                let prover = MockProver::run(9, &forged, vec![]).unwrap();
                let failures = prover.verify().unwrap_err();
                let [VerifyFailure::ConstraintNotSatisfied { constraint, .. }] = &failures[..]
                else {
                    panic!("one equation refuses: {failures:?}");
                };
                assert_eq!(*constraint, (gate.into(), equation, "").into());
                assert!(!proves(&forged), "table {table}, equation {equation}");
            }
        }
    }

    /// A step of the chip, with the values that a prover gives it in place of its own.
    #[derive(Clone, Copy, Debug)]
    enum Step {
        /// [`Edwards::point`] of `(u, v)`, with a value for `u v`.
        Point(Fq, Fq, Fq),
        /// [`Edwards::double`] of [`base`], with a value for `w`.
        Double(Fq),
        /// [`Edwards::add`] of [`base`] and the generator, with values for `x` and `c`.
        Sum(Fq, Fq),
    }

    impl Circuit<pallas::Base> for Step {
        type Config = EdwardsConfig<Fq>;
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            *self
        }

        fn configure(meta: &mut ConstraintSystem<pallas::Base>) -> Self::Config {
            EdwardsConfig::configure(meta, d())
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<pallas::Base>,
        ) -> Result<(), Error> {
            let edwards = config.load(layouter.namespace(|| "constants"))?;
            let one = Fq::ONE;
            let (u, v) = match *self {
                Self::Point(u, v, _) => (u, v),
                _ => (base().get_u(), base().get_v()),
            };
            let u_value = edwards.coordinate(layouter.namespace(|| "u"), Value::known(u))?;
            let v_value = edwards.coordinate(layouter.namespace(|| "v"), Value::known(v))?;
            if let Self::Point(_, _, uv) = *self {
                let products = Value::known([uv, d() * uv]);
                let layouter = layouter.namespace(|| "point");
                return edwards
                    .assign_point(layouter, u_value, v_value, products)
                    .map(drop);
            }
            let point = edwards.point(layouter.namespace(|| "point"), u_value, v_value)?;
            match *self {
                Self::Point(..) => unreachable!("laid out above"),
                Self::Double(w) => {
                    let u3 = u.double() * v * w.invert().unwrap();
                    let v3 = (v.square() + u.square()) * (one.double() - w).invert().unwrap();
                    let values = Value::known([w, u3, v3]);
                    edwards.assign_double(layouter.namespace(|| "double"), &point, values)?;
                }
                Self::Sum(x, c) => {
                    let other = ExtendedPoint::generator().to_affine();
                    let (u2, v2) = (other.get_u(), other.get_v());
                    let u_value =
                        edwards.coordinate(layouter.namespace(|| "u"), Value::known(u2))?;
                    let v_value =
                        edwards.coordinate(layouter.namespace(|| "v"), Value::known(v2))?;
                    let other = edwards.point(layouter.namespace(|| "point"), u_value, v_value)?;
                    let other = edwards.operand(layouter.namespace(|| "operand"), &other)?;
                    let y = v * v2;
                    let u3 = (u * v2 + v * u2) * (one + c).invert().unwrap();
                    let v3 = (y + u * u2) * (one - c).invert().unwrap();
                    let values = Value::known([x, y, c, u3, v3]);
                    edwards.assign_sum(layouter.namespace(|| "sum"), &point, &other, values)?;
                }
            }
            Ok(())
        }
    }

    /// Checks that one congruence refuses `forged` under the mock prover, and that Hinoki
    /// has no proof of it, where it proves `honest`.
    fn only_a_congruence_refuses(honest: Step, forged: Step) {
        let (key, inputs) = key(&honest, &[], &[]);
        let proves = |step: &Step| {
            let proof = key.prove_circuit_with_binary(step, &[], &inputs);
            proof.is_ok_and(|proof| key.verify(&[], &proof))
        };
        assert!(proves(&honest));

        let prover = MockProver::run(8, &forged, vec![]).unwrap();
        let mut congruences = Vec::new();
        for failure in prover.verify().unwrap_err() {
            let VerifyFailure::ConstraintNotSatisfied {
                location: FailureLocation::InRegion { region, .. },
                ..
            } = failure
            else {
                panic!("a congruence refuses: {failure:?}");
            };
            if !congruences.contains(&region) {
                congruences.push(region);
            }
        }
        assert_eq!(congruences.len(), 1, "{forged:?}");
        assert!(!proves(&forged), "{forged:?}");
    }

    /// `point`, `double` and `add` lay out the values that they compute, and each of their
    /// congruences refuses values that the others accept:
    ///
    /// - a pair off the curve, with its own `u v`: the curve equation refuses it;
    /// - a pair off the curve, with a `t` for `u v` such that `d t^2 = v^2 - u^2 - 1`, so
    ///   that the curve equation holds: the congruence of `u v` refuses it;
    /// - a `w` that is one more, with the double that follows from it: that of `w`;
    /// - a `c` that is one more, with the sum that follows from it: that of `c`;
    /// - the same `c`, with the `x` whose product with `y` it is: that of `x`.
    #[test]
    fn hinoki_rejects_a_step_that_one_congruence_refuses() {
        let one = Fq::ONE;
        let (u, v) = (base().get_u(), base().get_v());
        let on_curve = |v: Fq| v.square() - u.square() == one + d() * u.square() * v.square();
        let honest = Step::Point(u, v, u * v);
        assert!(!on_curve(v + one));
        only_a_congruence_refuses(honest, Step::Point(u, v + one, u * (v + one)));
        let (off, t) = (1..)
            .find_map(|step: u64| {
                let off = v + Fq::from(step);
                let square = (off.square() - u.square() - one) * d().invert().unwrap();
                let t = Option::<Fq>::from(square.sqrt())?;
                (!on_curve(off)).then_some((off, t))
            })
            .unwrap();
        only_a_congruence_refuses(honest, Step::Point(u, off, t));

        let w = v.square() - u.square();
        only_a_congruence_refuses(Step::Double(w), Step::Double(w + one));

        let other = ExtendedPoint::generator().to_affine();
        let (x, y) = (d() * u * other.get_u(), v * other.get_v());
        let c = x * y;
        let honest = Step::Sum(x, c);
        only_a_congruence_refuses(honest, Step::Sum(x, c + one));
        let x = (c + one) * y.invert().unwrap();
        only_a_congruence_refuses(honest, Step::Sum(x, c + one));
    }
}

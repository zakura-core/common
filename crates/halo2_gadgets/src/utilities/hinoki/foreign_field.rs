//! Arithmetic modulo a prime of 255 bits other than the order of the Pallas base field.
//! The chip, `ForeignFieldConfig`, is internal to this crate, where
//! [`edwards`](super::edwards) is built on it.
//!
//! A [`ForeignValue`] is an integer below 2^255, as four limbs in radix 2^68, least
//! significant first. It need not be below the modulus. The widths of its cells bound the
//! limbs. Hinoki stores a cell of `ForeignFieldConfig::witness` in as many bits as its
//! column requires, and a binary circuit binds the cells of
//! `ForeignFieldConfig::witness_bound`, which also gives it the bits of the value.
//! [`MockProver`] checks neither.
//!
//! `ForeignFieldConfig::constrain` enforces one congruence of degree two,
//!
//! ```text
//! s_1 a_1 b_1 + s_2 a_2 b_2 + s_3 a_3 b_3 + l_1 t_1 + l_2 t_2 + c = 0  (mod m).
//! ```
//!
//! It witnesses the quotient `k` for which the left side is `(k - 2^258) m` over the
//! integers. That equality is checked modulo the order `p` of the Pallas base field, and
//! modulo 2^272 by the limbs, with two carries. See `ForeignFieldConfig::constrain` for
//! why that makes the two sides equal.
//!
//! [`MockProver`]: halo2_proofs::dev::MockProver

use std::{
    array,
    ops::{Add, Mul, Sub},
};

use ff::{Field, PrimeField};
use halo2_proofs::{
    circuit::{AssignedCell, Layouter, Region, Value},
    plonk::{Advice, Column, ConstraintSystem, Error, Expression, Fixed, Selector},
    poly::Rotation,
};
use num_bigint::{BigInt, BigUint, Sign};
use pasta_curves::pallas;

use super::rigidity::Witness;

type Cell = AssignedCell<pallas::Base, pallas::Base>;

/// The number of limbs of a value.
pub const LIMBS: usize = 4;
/// The bits of each limb but the last. With limbs of `w` bits, a congruence holds modulo
/// `p 2^(4 w)`, which has to exceed the 2^516 that one can reach, and its halves reach
/// about `2^(3 w + 3)`, which has to stay below `p`. That leaves 66 to 83 bits, so a
/// value takes four limbs, and 68 bits leave ten bits of room.
const LIMB_BITS: usize = 68;
/// The bits of a value.
pub const VALUE_BITS: usize = 255;
/// The bits of the last limb of a value.
const TOP_BITS: usize = VALUE_BITS - (LIMBS - 1) * LIMB_BITS;
/// The bits of each limb of a value, in order.
pub const LIMB_WIDTHS: [usize; LIMBS] = [LIMB_BITS, LIMB_BITS, LIMB_BITS, TOP_BITS];
/// The bits of the last limb of a quotient. A quotient is below 2^259.
const QUOTIENT_TOP_BITS: usize = TOP_BITS + 4;
/// The quotient is witnessed with 2^258 added, which keeps it positive.
const QUOTIENT_OFFSET_BITS: usize = 258;
/// A carry is witnessed with 2^72 added, in 73 bits.
const CARRY_BITS: usize = 73;
// A carry counts 2^136 in its half of a congruence, and the two have to stay below `p`. A
// carry of 119 bits lets a half wrap around `p`, and a false congruence then holds.
const _: () = assert!(CARRY_BITS + 2 * LIMB_BITS < pallas::Base::NUM_BITS as usize);
/// The most products and other terms of a congruence.
const PRODUCTS: usize = 3;
const TERMS: usize = 2;
/// The bounds on the coefficients of a congruence: the sums of the absolute values of
/// those of its products and of its other terms, and the absolute value of its constant.
const PRODUCT_WEIGHT: u64 = 6;
const TERM_WEIGHT: u64 = 4;
const CONSTANT_BOUND: u64 = 1 << 16;

/// An integer below 2^255, as limbs whose widths bound them or that are fixed.
#[derive(Clone, Debug)]
pub struct ForeignValue([Cell; LIMBS]);

impl ForeignValue {
    /// The limbs, least significant first.
    pub(crate) fn limbs(&self) -> &[Cell; LIMBS] {
        &self.0
    }

    /// The integer that the limbs hold.
    pub(crate) fn integer(&self) -> Value<BigUint> {
        let limbs: Value<Vec<_>> = self
            .0
            .iter()
            .map(|limb| limb.value().map(natural))
            .collect();
        limbs.map(|limbs| unsigned(&limbs))
    }
}

/// The integer that a field element holds.
pub(crate) fn natural(value: &pallas::Base) -> BigUint {
    BigUint::from_bytes_le(value.to_repr().as_ref())
}

/// The integer that limbs hold.
pub(crate) fn unsigned(limbs: &[BigUint]) -> BigUint {
    let zero = BigUint::default();
    limbs
        .iter()
        .rev()
        .fold(zero, |sum, limb| (sum << LIMB_BITS) + limb)
}

/// The field element of an integer.
fn field(value: &BigInt) -> pallas::Base {
    let order = natural(&-pallas::Base::ONE) + 1u8;
    let mut repr = [0; 32];
    let bytes = (value.magnitude() % order).to_bytes_le();
    repr[..bytes.len()].copy_from_slice(&bytes);
    let element = pallas::Base::from_repr(repr).expect("reduced");
    match value.sign() {
        Sign::Minus => -element,
        _ => element,
    }
}

/// The limbs of an integer. The last holds whatever is left.
fn split(value: &BigUint) -> [BigInt; LIMBS] {
    let mask = (BigUint::from(1u8) << LIMB_BITS) - 1u8;
    array::from_fn(|index| {
        let rest = value >> (index * LIMB_BITS);
        BigInt::from(if index + 1 < LIMBS {
            rest & &mask
        } else {
            rest
        })
    })
}

/// The limbs of an integer, as field elements.
pub(crate) fn limb_elements(value: &BigUint) -> [pallas::Base; LIMBS] {
    split(value).map(|limb| field(&limb))
}

/// The integer that limbs hold, by Horner's rule.
fn compose<T: Clone + Add<Output = T> + Mul<Output = T>>(limbs: &[T; LIMBS], radix: &T) -> T {
    let mut limbs = limbs.iter().rev().cloned();
    let top = limbs.next().expect("a limb");
    limbs.fold(top, |sum, limb| sum * radix.clone() + limb)
}

/// The two halves of `a b` modulo 2^272: what counts 1, and what counts 2^136. Each is a
/// sum of products of two linear forms, which Hinoki keeps as they are.
fn low_halves<T: Clone + Add<Output = T> + Mul<Output = T>>(
    a: &[T; LIMBS],
    b: &[T; LIMBS],
    radix: &T,
) -> [T; 2] {
    let pair = |low: usize| b[low].clone() + radix.clone() * b[low + 1].clone();
    let last = |limb: &T| (radix.clone() * limb.clone()) * b[0].clone();
    [
        a[0].clone() * pair(0) + last(&a[1]),
        a[0].clone() * pair(2) + a[1].clone() * pair(1) + a[2].clone() * pair(0) + last(&a[3]),
    ]
}

/// One congruence, over the integers or over the expressions of its gate.
struct Congruence<T> {
    /// Each product, with its coefficient.
    products: Vec<(T, [[T; LIMBS]; 2])>,
    /// Each other term, with its coefficient.
    terms: Vec<(T, [T; LIMBS])>,
    constant: T,
    quotient: [T; LIMBS],
}

/// What a congruence is checked against, over the same ring.
#[derive(Clone, Debug)]
struct Modulus<T> {
    radix: T,
    modulus: T,
    limbs: [T; LIMBS],
    /// `2^258 m`, and its two halves modulo 2^272.
    offset: T,
    offset_halves: [T; 2],
}

impl<T: Clone + Add<Output = T> + Sub<Output = T> + Mul<Output = T>> Congruence<T> {
    /// The left side less `(k - 2^258) m`: the whole, and its two halves modulo 2^272.
    fn differences(&self, modulus: &Modulus<T>) -> [T; 3] {
        let radix = &modulus.radix;
        let [low, high] = low_halves(&self.quotient, &modulus.limbs, radix);
        let [offset_low, offset_high] = modulus.offset_halves.clone();
        let mut whole = self.constant.clone() + modulus.offset.clone()
            - compose(&self.quotient, radix) * modulus.modulus.clone();
        let mut low = self.constant.clone() + offset_low - low;
        let mut high = offset_high - high;
        // A coefficient is the left factor, so that Hinoki never reads the operands of an
        // absent product or term.
        for (coefficient, [a, b]) in &self.products {
            let [product_low, product_high] = low_halves(a, b, radix);
            whole = whole + coefficient.clone() * (compose(a, radix) * compose(b, radix));
            low = low + coefficient.clone() * product_low;
            high = high + coefficient.clone() * product_high;
        }
        for (coefficient, term) in &self.terms {
            let half = |low: usize| term[low].clone() + radix.clone() * term[low + 1].clone();
            whole = whole + coefficient.clone() * compose(term, radix);
            low = low + coefficient.clone() * half(0);
            high = high + coefficient.clone() * half(2);
        }
        [whole, low, high]
    }
}

/// Configuration of the chip.
#[derive(Clone, Debug)]
pub(crate) struct ForeignFieldConfig {
    integers: Modulus<BigInt>,
    /// The limbs of a value or of a quotient, but the last, and then a column for the last
    /// limb of each. Each column requires the width of its cells.
    limbs: [Column<Advice>; LIMBS - 1],
    top: Column<Advice>,
    quotient_top: Column<Advice>,
    carries: [Column<Advice>; 2],
    /// The limbs of a value that a binary circuit binds.
    bound: [Column<Advice>; LIMBS],
    /// The operands of a congruence, a limb to a row.
    factors: [[Column<Advice>; 2]; PRODUCTS],
    terms: [Column<Advice>; TERMS],
    quotient: Column<Advice>,
    carry: Column<Advice>,
    product_coefficients: [Column<Fixed>; PRODUCTS],
    term_coefficients: [Column<Fixed>; TERMS],
    constant: Column<Fixed>,
    congruence: Selector,
}

impl ForeignFieldConfig {
    /// Configures the chip for a prime `modulus` of 255 bits above `3 2^253`, with its
    /// own columns. Below that, the quotient of a congruence can be out of its range.
    ///
    /// # Panics
    ///
    /// Panics for a modulus of another size.
    pub fn configure(meta: &mut ConstraintSystem<pallas::Base>, modulus: &BigUint) -> Self {
        assert_eq!(modulus.bits(), VALUE_BITS as u64);
        let offset = modulus << QUOTIENT_OFFSET_BITS;
        // What the left side of a congruence stays below, in absolute value.
        let reach = (BigUint::from(PRODUCT_WEIGHT) << (2 * VALUE_BITS))
            + (BigUint::from(TERM_WEIGHT) << VALUE_BITS)
            + CONSTANT_BOUND;
        assert!(reach < offset, "a modulus above 3 2^253");
        let mut narrow = |width| {
            let column = meta.advice_column();
            meta.enable_equality(column);
            meta.require_advice_width(column, width);
            column
        };
        let limbs = array::from_fn(|_| narrow(LIMB_BITS));
        let top = narrow(TOP_BITS);
        let quotient_top = narrow(QUOTIENT_TOP_BITS);
        let carries = array::from_fn(|_| narrow(CARRY_BITS));
        let bound = LIMB_WIDTHS.map(|width| {
            let column = meta.advice_column();
            meta.enable_equality(column);
            meta.require_exact_binary_bindings(column, width, &[]);
            column
        });
        let mut operand = || {
            let column = meta.advice_column();
            meta.enable_equality(column);
            column
        };
        let factors = array::from_fn(|_| array::from_fn(|_| operand()));
        let terms = array::from_fn(|_| operand());
        let [quotient, carry] = array::from_fn(|_| operand());
        let product_coefficients = array::from_fn(|_| meta.fixed_column());
        let term_coefficients = array::from_fn(|_| meta.fixed_column());
        let constant = meta.fixed_column();
        let constants = meta.fixed_column();
        meta.enable_constant(constants);
        let congruence = meta.selector();

        let [o0, o1, o2, o3] = split(&(&offset % (BigUint::from(1u8) << (LIMBS * LIMB_BITS))));
        let radix = BigInt::from(1) << LIMB_BITS;
        let integers = Modulus {
            modulus: modulus.clone().into(),
            limbs: split(modulus),
            offset: offset.into(),
            offset_halves: [o0 + &radix * o1, o2 + &radix * o3],
            radix,
        };

        meta.create_gate("foreign field congruence", |meta| {
            let q = meta.query_selector(congruence);
            let mut operand = |column| -> [Expression<pallas::Base>; LIMBS] {
                array::from_fn(|limb| meta.query_advice(column, Rotation(limb as i32)))
            };
            let products = factors.map(|pair| pair.map(&mut operand));
            let terms = terms.map(&mut operand);
            let quotient = operand(quotient);
            let [first, second] = [0, 1].map(|row| {
                meta.query_advice(carry, Rotation(row))
                    - Expression::Constant(pallas::Base::from_u128(1 << (CARRY_BITS - 1)))
            });
            let congruence = Congruence {
                products: products
                    .into_iter()
                    .zip(product_coefficients)
                    .map(|(factors, coefficient)| (meta.query_fixed(coefficient), factors))
                    .collect(),
                terms: terms
                    .into_iter()
                    .zip(term_coefficients)
                    .map(|(term, coefficient)| (meta.query_fixed(coefficient), term))
                    .collect(),
                constant: meta.query_fixed(constant),
                quotient,
            };
            let constant = |value: &BigInt| Expression::Constant(field(value));
            let [whole, low, high] = congruence.differences(&Modulus {
                radix: constant(&integers.radix),
                modulus: constant(&integers.modulus),
                limbs: integers.limbs.each_ref().map(constant),
                offset: constant(&integers.offset),
                offset_halves: integers.offset_halves.each_ref().map(constant),
            });
            let half = Expression::Constant(field(&(BigInt::from(1) << (2 * LIMB_BITS))));
            [
                q.clone() * whole,
                q.clone() * (low - first.clone() * half.clone()),
                q * (high + first - second * half),
            ]
        });
        Self {
            integers,
            limbs,
            top,
            quotient_top,
            carries,
            bound,
            factors,
            terms,
            quotient,
            carry,
            product_coefficients,
            term_coefficients,
            constant,
            congruence,
        }
    }

    /// The modulus.
    pub fn modulus(&self) -> &BigUint {
        self.integers.modulus.magnitude()
    }

    /// Witness the limbs of `value` on the first row of a region, in `columns`.
    fn witness_limbs(
        region: &mut Region<'_, pallas::Base>,
        columns: [Column<Advice>; LIMBS],
        value: &Value<[pallas::Base; LIMBS]>,
    ) -> Result<[Cell; LIMBS], Error> {
        let mut cells = Vec::with_capacity(LIMBS);
        for (limb, column) in columns.into_iter().enumerate() {
            let value = || value.as_ref().map(|value| value[limb]);
            cells.push(region.witness(|| "foreign limb", column, 0, value)?);
        }
        Ok(cells.try_into().expect("four limbs"))
    }

    /// Witness a value. The widths of its cells bound it below 2^255, and nothing else
    /// constrains it.
    pub fn witness(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        value: Value<BigUint>,
    ) -> Result<ForeignValue, Error> {
        let value = value.map(|value| limb_elements(&value));
        let [a, b, c] = self.limbs;
        layouter.assign_region(
            || "foreign value",
            |mut region| {
                Self::witness_limbs(&mut region, [a, b, c, self.top], &value).map(ForeignValue)
            },
        )
    }

    /// Witness a value in a region named `region`, whose four cells a binary circuit has
    /// to bind, in order, to the bits that [`LIMB_WIDTHS`] counts. Nothing else constrains
    /// the value.
    pub fn witness_bound(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        region: &'static str,
        value: Value<BigUint>,
    ) -> Result<ForeignValue, Error> {
        let value = value.map(|value| limb_elements(&value));
        layouter.assign_region(
            || region,
            |mut region| Self::witness_limbs(&mut region, self.bound, &value).map(ForeignValue),
        )
    }

    /// A fixed value below 2^255.
    pub fn constant(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        value: &BigUint,
    ) -> Result<ForeignValue, Error> {
        if value.bits() > VALUE_BITS as u64 {
            return Err(Error::Synthesis);
        }
        layouter.assign_region(
            || "foreign constant",
            |mut region| {
                let limbs = limb_elements(value)
                    .into_iter()
                    .enumerate()
                    .map(|(row, limb)| {
                        let column = self.factors[0][0];
                        region.assign_advice_from_constant(|| "limb", column, row, limb)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(ForeignValue(limbs.try_into().expect("four limbs")))
            },
        )
    }

    /// Enforce that `sum of s a b + sum of l t + constant` is a multiple of the modulus,
    /// for up to three `products` `(s, a, b)` and two `terms` `(l, t)`.
    ///
    /// Returns [`Error::Synthesis`] if there are more, or if the absolute values of the
    /// `s` sum to more than 6, those of the `l` to more than 4, or the constant is above
    /// 2^16 in absolute value.
    ///
    /// # Soundness
    ///
    /// Write `E` for the left side less `(k - 2^258) m`, where the widths bound the
    /// witnessed `k` below 2^259. Every value is below 2^255 and `m` is too, so
    /// `|E| < (6 + 1) 2^510 + 2^514 < 2^516`.
    ///
    /// The gate checks `E = 0` modulo `p`, and that the two halves of `E` modulo 2^272
    /// are the carries that it witnesses: `E_low = c_1 2^136` and
    /// `E_high + c_1 = c_2 2^136`. Each half is below 2^210 in absolute value and each
    /// carry at most 2^72, so neither equation wraps around `p`, and both hold over the
    /// integers. Then 2^272 divides `E`, as `p` does, and `|E| < p 2^272` leaves
    /// `E = 0`.
    ///
    /// # Completeness
    ///
    /// The left side is above `-2^258 m` and below `2^258 m`, since
    /// `6 2^510 + 4 2^255 + 2^16 < 2^258 m`, which [`Self::configure`] checks. So `k` is
    /// positive and below 2^259. Each half, the second with the first carry, is at most
    /// `7 2^205 + 2^193` in absolute value, which bounds the carries by `2^72`.
    pub fn constrain(
        &self,
        layouter: impl Layouter<pallas::Base>,
        products: &[(i64, &ForeignValue, &ForeignValue)],
        terms: &[(i64, &ForeignValue)],
        constant: i64,
    ) -> Result<(), Error> {
        let weight = |coefficients: &mut dyn Iterator<Item = i64>| -> u128 {
            coefficients.map(|c| u128::from(c.unsigned_abs())).sum()
        };
        if products.len() > PRODUCTS
            || terms.len() > TERMS
            || weight(&mut products.iter().map(|product| product.0)) > PRODUCT_WEIGHT.into()
            || weight(&mut terms.iter().map(|term| term.0)) > TERM_WEIGHT.into()
            || constant.unsigned_abs() > CONSTANT_BOUND
        {
            return Err(Error::Synthesis);
        }

        // The quotient and the carries that an honest prover computes. With values that
        // satisfy no congruence, they are rounded down.
        let read = |value: &ForeignValue| -> Value<[BigInt; LIMBS]> {
            let limbs: Value<Vec<_>> = value
                .0
                .iter()
                .map(|limb| limb.value().map(natural).map(BigInt::from))
                .collect();
            limbs.map(|limbs| limbs.try_into().expect("four limbs"))
        };
        let operands = products
            .iter()
            .map(|(coefficient, a, b)| {
                read(a)
                    .zip(read(b))
                    .map(|(a, b)| (BigInt::from(*coefficient), [a, b]))
            })
            .collect::<Value<Vec<_>>>()
            .zip(
                terms
                    .iter()
                    .map(|(coefficient, term)| {
                        read(term).map(|term| (BigInt::from(*coefficient), term))
                    })
                    .collect::<Value<Vec<_>>>(),
            );
        let witness = operands.map(|(products, terms)| {
            let mut congruence = Congruence {
                products,
                terms,
                constant: BigInt::from(constant),
                quotient: array::from_fn(|_| BigInt::default()),
            };
            let [whole, ..] = congruence.differences(&self.integers);
            let quotient = floor_div(&whole, &self.integers.modulus);
            congruence.quotient = split(&quotient.to_biguint().unwrap_or_default());
            let [_, low, high] = congruence.differences(&self.integers);
            let offset = BigInt::from(1) << (CARRY_BITS - 1);
            let first: BigInt = low >> (2 * LIMB_BITS);
            let second: BigInt = (high + &first) >> (2 * LIMB_BITS);
            (
                congruence.quotient.map(|limb| field(&limb)),
                [first, second].map(|carry| field(&(carry + &offset))),
            )
        });
        self.assign(layouter, products, terms, constant, &witness)
    }

    /// Lay out a congruence with the limbs of the quotient and the carries that the
    /// prover gives. [`Self::constrain`] bounds the coefficients, and gives the witness
    /// of a congruence that holds.
    fn assign(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        products: &[(i64, &ForeignValue, &ForeignValue)],
        terms: &[(i64, &ForeignValue)],
        constant: i64,
        witness: &Value<([pallas::Base; LIMBS], [pallas::Base; 2])>,
    ) -> Result<(), Error> {
        let [a, b, c] = self.limbs;
        let (quotient, carries) = layouter.assign_region(
            || "foreign quotient",
            |mut region| {
                let quotient = witness.as_ref().map(|(quotient, _)| *quotient);
                let quotient =
                    Self::witness_limbs(&mut region, [a, b, c, self.quotient_top], &quotient)?;
                let mut carries = Vec::with_capacity(self.carries.len());
                for (index, column) in self.carries.into_iter().enumerate() {
                    let value = || witness.as_ref().map(|(_, carries)| carries[index]);
                    carries.push(region.witness(|| "foreign carry", column, 0, value)?);
                }
                Ok((quotient, carries))
            },
        )?;
        layouter.assign_region(
            || "foreign congruence",
            |mut region| {
                self.congruence.enable(&mut region, 0)?;
                let mut fix = |column, value: i64| {
                    let value = field(&BigInt::from(value));
                    region.assign_fixed(|| "coefficient", column, 0, || Value::known(value))
                };
                for (index, &column) in self.product_coefficients.iter().enumerate() {
                    fix(column, products.get(index).map_or(0, |product| product.0))?;
                }
                for (index, &column) in self.term_coefficients.iter().enumerate() {
                    fix(column, terms.get(index).map_or(0, |term| term.0))?;
                }
                fix(self.constant, constant)?;

                // The cells of an absent operand hold zero. Its coefficient is zero too,
                // so no check reads them.
                let mut place = |column, cells: Option<&[Cell]>, rows: usize| {
                    for row in 0..rows {
                        match cells {
                            Some(cells) => {
                                cells[row].copy_advice(|| "operand", &mut region, column, row)?;
                            }
                            None => {
                                let zero = || Value::known(pallas::Base::ZERO);
                                region.assign_advice(|| "absent", column, row, zero)?;
                            }
                        }
                    }
                    Ok::<_, Error>(())
                };
                for (index, [a, b]) in self.factors.into_iter().enumerate() {
                    let product = products.get(index);
                    place(a, product.map(|product| &product.1.0[..]), LIMBS)?;
                    place(b, product.map(|product| &product.2.0[..]), LIMBS)?;
                }
                for (index, column) in self.terms.into_iter().enumerate() {
                    place(column, terms.get(index).map(|term| &term.1.0[..]), LIMBS)?;
                }
                place(self.quotient, Some(&quotient), LIMBS)?;
                place(self.carry, Some(&carries), carries.len())
            },
        )
    }

    /// Enforce that two values are congruent.
    pub fn congruent(
        &self,
        layouter: impl Layouter<pallas::Base>,
        a: &ForeignValue,
        b: &ForeignValue,
    ) -> Result<(), Error> {
        self.constrain(layouter, &[], &[(1, a), (-1, b)], 0)
    }

    /// Enforce that a value is not a multiple of the modulus, which has to be prime.
    pub fn nonzero(
        &self,
        mut layouter: impl Layouter<pallas::Base>,
        value: &ForeignValue,
    ) -> Result<(), Error> {
        // A multiple has no inverse, and the congruence fails for whatever is witnessed.
        let inverse = value
            .integer()
            .map(|value| value.modinv(self.modulus()).unwrap_or_default());
        let inverse = self.witness(layouter.namespace(|| "inverse"), inverse)?;
        self.constrain(layouter, &[(1, value, &inverse)], &[], -1)
    }
}

/// `a / b` rounded down, for a positive `b`.
fn floor_div(a: &BigInt, b: &BigInt) -> BigInt {
    let quotient = a / b;
    if (a % b).sign() == Sign::Minus {
        quotient - 1
    } else {
        quotient
    }
}

#[cfg(test)]
mod tests {
    use halo2_proofs::{
        circuit::SimpleFloorPlanner,
        dev::{MockProver, VerifyFailure},
        plonk::{Circuit, Instance},
    };
    use hinoki::{
        BinaryCircuitBuilder, CircuitLayout, HinokiKey, InstanceShape, InstanceValue,
        OpeningProfile,
    };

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
    const BOUND_REGION: &str = "bound value";
    /// What Hinoki's prover answers for a cell that does not fit its column.
    const TOO_WIDE: &str = "Pallas witness exceeds its packed width";

    /// The order of the base field of Jubjub.
    fn modulus() -> BigUint {
        BigUint::parse_bytes(
            b"73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001",
            16,
        )
        .unwrap()
    }

    /// The order of the Pallas base field.
    fn order() -> BigUint {
        natural(&-pallas::Base::ONE) + 1u8
    }

    /// What a prover can witness that the gate accepts, and that the width of a column
    /// alone refuses.
    #[derive(Clone, Copy, Debug)]
    enum Forged {
        /// The last `x`, with 2^68 moved from the next limb into this one.
        Limb(usize),
        /// A value that is not a multiple of the modulus, as one, with a quotient of 272
        /// bits.
        Quotient,
        /// The modulus, as non-zero, with carries that hold modulo `p` alone.
        Carries,
        /// A product whose two sides differ by `p`. The first half of its congruence wraps
        /// around `p` once, which takes a carry of 119 bits.
        Wrap,
    }

    /// The quotient of a congruence as a prover picked it, with the carries that satisfy
    /// the gate for it modulo `p`.
    fn solve(
        config: &ForeignFieldConfig,
        congruence: &Congruence<BigInt>,
    ) -> ([pallas::Base; LIMBS], [pallas::Base; 2]) {
        let [_, low, high] = congruence.differences(&config.integers);
        let half = field(&(BigInt::from(1) << (2 * LIMB_BITS)))
            .invert()
            .unwrap();
        let offset = pallas::Base::from_u128(1 << (CARRY_BITS - 1));
        let first = field(&low) * half;
        let second = (field(&high) + first) * half;
        (
            congruence.quotient.each_ref().map(field),
            [first + offset, second + offset],
        )
    }

    /// `rounds` times: `x <- x x + 2 x y - y`, from a fixed `x` and a `y` that a binary
    /// circuit binds. The last `x` is public, limb by limb.
    #[derive(Clone)]
    struct Squares {
        rounds: usize,
        known: bool,
        /// The multiples of the modulus that the prover adds to the last `x`.
        excess: u8,
        forged: Option<Forged>,
    }

    impl Squares {
        fn start() -> [BigUint; 2] {
            [modulus() - 5u8, modulus() / 3u8]
        }

        fn step(&self, round: usize, x: &BigUint, y: &BigUint) -> BigUint {
            let next = (x * x + 2u8 * x * y + modulus() - y) % modulus();
            if round + 1 == self.rounds {
                next + modulus() * self.excess
            } else {
                next
            }
        }

        fn result(&self) -> Vec<pallas::Base> {
            let [mut x, y] = Self::start();
            for round in 0..self.rounds {
                x = self.step(round, &x, &y);
            }
            limb_elements(&x).to_vec()
        }

        fn known<T>(&self, value: T) -> Value<T> {
            if self.known {
                Value::known(value)
            } else {
                Value::unknown()
            }
        }
    }

    impl Circuit<pallas::Base> for Squares {
        type Config = (ForeignFieldConfig, Column<Instance>);
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            Self {
                known: false,
                ..self.clone()
            }
        }

        fn configure(meta: &mut ConstraintSystem<pallas::Base>) -> Self::Config {
            let instance = meta.instance_column();
            meta.enable_equality(instance);
            (ForeignFieldConfig::configure(meta, &modulus()), instance)
        }

        fn synthesize(
            &self,
            (config, instance): Self::Config,
            mut layouter: impl Layouter<pallas::Base>,
        ) -> Result<(), Error> {
            let [x, y] = Self::start();
            let mut x = config.constant(layouter.namespace(|| "x"), &x)?;
            let y =
                config.witness_bound(layouter.namespace(|| "y"), BOUND_REGION, self.known(y))?;
            for round in 0..self.rounds {
                let next = x
                    .integer()
                    .zip(y.integer())
                    .map(|(x, y)| self.step(round, &x, &y));
                let next = config.witness(layouter.namespace(|| "next"), next)?;
                config.constrain(
                    layouter.namespace(|| "round"),
                    &[(1, &x, &x), (2, &x, &y)],
                    &[(-1, &y), (-1, &next)],
                    0,
                )?;
                x = next;
            }
            config.nonzero(layouter.namespace(|| "nonzero"), &x)?;
            for (row, limb) in x.limbs().iter().enumerate() {
                layouter.constrain_instance(limb.cell(), instance, row)?;
            }
            let offset = BigUint::from(1u8) << QUOTIENT_OFFSET_BITS;
            match self.forged {
                None => Ok(()),
                Some(Forged::Limb(limb)) => {
                    let limbs = x.integer().map(|x| {
                        let mut limbs = limb_elements(&x);
                        limbs[limb] += field(&(BigInt::from(1) << LIMB_BITS));
                        limbs[limb + 1] -= pallas::Base::ONE;
                        limbs
                    });
                    let [a, b, c] = config.limbs;
                    let moved = layouter.assign_region(
                        || "moved",
                        |mut region| {
                            let columns = [a, b, c, config.top];
                            ForeignFieldConfig::witness_limbs(&mut region, columns, &limbs)
                        },
                    )?;
                    config.congruent(layouter.namespace(|| "moved"), &ForeignValue(moved), &x)
                }
                Some(Forged::Quotient) => {
                    // `a + p 2^272` is a multiple of the modulus, and `a` is not.
                    let lift = order() << (LIMBS * LIMB_BITS);
                    let a = modulus() - &lift % modulus();
                    let congruence = Congruence {
                        products: vec![],
                        terms: vec![(1.into(), split(&a))],
                        constant: 0.into(),
                        quotient: split(&(offset + (&a + lift) / modulus())),
                    };
                    let witness = solve(&config, &congruence);
                    // The carries fit, so that the last limb of the quotient alone does not.
                    assert!(
                        witness
                            .1
                            .iter()
                            .all(|c| natural(c).bits() <= CARRY_BITS as u64)
                    );
                    let a = config.witness(layouter.namespace(|| "a"), self.known(a))?;
                    config.assign(layouter, &[], &[(1, &a)], 0, &self.known(witness))
                }
                Some(Forged::Carries) => {
                    let inverse = modulus().modinv(&order()).unwrap();
                    let congruence = Congruence {
                        products: vec![(1.into(), [split(&modulus()), split(&inverse)])],
                        terms: vec![],
                        constant: (-1).into(),
                        quotient: split(&offset),
                    };
                    let witness = self.known(solve(&config, &congruence));
                    let m = config.constant(layouter.namespace(|| "modulus"), &modulus())?;
                    let inverse =
                        config.witness(layouter.namespace(|| "inverse"), self.known(inverse))?;
                    config.assign(layouter, &[(1, &m, &inverse)], &[], -1, &witness)
                }
                Some(Forged::Wrap) => {
                    // `a b + p` is `t` more than a multiple of the modulus, and `a b` is not.
                    let [a, b] = Self::start();
                    let total = &a * &b + order();
                    let t = &total % modulus();
                    let congruence = Congruence {
                        products: vec![(1.into(), [split(&a), split(&b)])],
                        terms: vec![((-1).into(), split(&t))],
                        constant: 0.into(),
                        quotient: split(&(offset + (&total - &t) / modulus())),
                    };
                    let witness = solve(&config, &congruence);
                    // The quotient and the second carry fit, so that the first carry alone
                    // does not.
                    assert!(natural(&witness.0[LIMBS - 1]).bits() <= QUOTIENT_TOP_BITS as u64);
                    assert_eq!(natural(&witness.1[0]).bits(), 119);
                    assert!(natural(&witness.1[1]).bits() <= CARRY_BITS as u64);
                    let a = config.witness(layouter.namespace(|| "a"), self.known(a))?;
                    let b = config.witness(layouter.namespace(|| "b"), self.known(b))?;
                    let t = config.witness(layouter.namespace(|| "t"), self.known(t))?;
                    let witness = self.known(witness);
                    config.assign(layouter, &[(1, &a, &b)], &[(-1, &t)], 0, &witness)
                }
            }
        }
    }

    #[test]
    #[should_panic(expected = "a modulus above 3 2^253")]
    fn a_modulus_whose_quotients_do_not_fit_is_refused() {
        let modulus = BigUint::from(3u8) << 253;
        ForeignFieldConfig::configure(&mut ConstraintSystem::default(), &modulus);
    }

    #[test]
    fn congruences_hold_for_the_values_of_the_field() {
        let circuit = Squares {
            rounds: 5,
            known: true,
            excess: 0,
            forged: None,
        };
        let prover = MockProver::run(8, &circuit, vec![circuit.result()]).unwrap();
        prover.assert_satisfied();
        let mut wrong = circuit.result();
        wrong[0] += pallas::Base::ONE;
        let prover = MockProver::run(8, &circuit, vec![wrong]).unwrap();
        assert!(prover.verify().is_err());
    }

    /// A lie about one cell shows that something pins the cell. It does not show that each
    /// equation of the gate is needed, since another may refuse the same lie. The forged
    /// witnesses of `hinoki_rejects_what_one_equation_of_the_gate_refuses` show that.
    #[cfg(feature = "test-rigidity")]
    #[test]
    fn every_witness_is_pinned() {
        use crate::utilities::hinoki::rigidity;

        let circuit = Squares {
            rounds: 2,
            known: true,
            excess: 0,
            forged: None,
        };
        let run = || MockProver::run(8, &circuit, vec![circuit.result()]).unwrap();
        let (prover, sites) = rigidity::sites(run);
        prover.assert_satisfied();
        // The limbs of `y`, of each `x`, of the inverse, and of the quotient of each
        // congruence with its two carries.
        assert_eq!(sites.len(), 4 * (1 + 2 + 1) + 6 * (2 + 1));
        for index in 0..sites.len() {
            assert!(rigidity::lie(index, run).0.verify().is_err(), "{index}");
        }
    }

    /// Prove with Hinoki and verify, or why there is no proof.
    fn proves(circuit: &Squares, instance: &[pallas::Base]) -> Result<bool, String> {
        let mut bound = Vec::new();
        CircuitLayout::from_circuit(ROW_LOG, circuit, |_, name, cell| {
            if name == BOUND_REGION {
                bound.push(cell);
            }
        })
        .unwrap();
        assert_eq!(bound.len(), LIMBS);
        let mut binary = BinaryCircuitBuilder::new();
        for (cell, width) in bound.into_iter().zip(LIMB_WIDTHS) {
            let bits: Vec<_> = (0..width).map(|_| binary.input().unwrap()).collect();
            binary.bind(cell, &bits).unwrap();
        }
        let key = HinokiKey::from_circuit_with_separated_binary(
            ROW_LOG,
            circuit,
            b"foreign field test",
            InstanceShape::new([vec![InstanceValue::Field; LIMBS]]),
            binary.build().unwrap(),
            PROFILE,
        )
        .unwrap();
        let [_, y] = Squares::start();
        let inputs: Vec<_> = (0..VALUE_BITS as u64).map(|bit| y.bit(bit)).collect();
        let proof = key.prove_circuit_with_binary(circuit, &[instance], &inputs)?;
        Ok(key.verify(&[instance], &proof))
    }

    #[test]
    fn hinoki_proves_congruences() {
        let circuit = Squares {
            rounds: 8,
            known: true,
            excess: 0,
            forged: None,
        };
        let instance = circuit.result();
        assert_eq!(proves(&circuit, &instance), Ok(true));
        let mut wrong = instance.clone();
        wrong[0] += pallas::Base::ONE;
        assert_ne!(proves(&circuit, &wrong), Ok(true));
    }

    /// The relation of Halo 2 holds for a value of 256 bits, and [`MockProver`] accepts
    /// it. Hinoki has no room for the last bit.
    #[test]
    fn hinoki_rejects_a_limb_wider_than_its_column() {
        let circuit = Squares {
            rounds: 8,
            known: true,
            excess: 2,
            forged: None,
        };
        let instance = circuit.result();
        let prover = MockProver::run(8, &circuit, vec![instance.clone()]).unwrap();
        prover.assert_satisfied();
        assert_eq!(proves(&circuit, &instance), Err(TOO_WIDE.into()));
    }

    /// Checks that the relation of Halo 2 holds for what a prover forged, so that
    /// [`MockProver`] accepts it, and that Hinoki refuses it for a width.
    fn only_a_width_refuses(forged: Forged) {
        let circuit = Squares {
            rounds: 1,
            known: true,
            excess: 0,
            forged: Some(forged),
        };
        let instance = circuit.result();
        let prover = MockProver::run(8, &circuit, vec![instance.clone()]).unwrap();
        prover.assert_satisfied();
        assert_eq!(
            proves(&circuit, &instance),
            Err(TOO_WIDE.into()),
            "{forged:?}"
        );
    }

    /// The limbs of a value and of a quotient share three columns of 68 bits. With 2^68
    /// moved down a limb, a value is the same integer and its limb has 69 bits.
    #[test]
    fn hinoki_rejects_a_limb_of_69_bits() {
        for limb in 0..LIMBS - 1 {
            only_a_width_refuses(Forged::Limb(limb));
        }
    }

    /// A congruence holds modulo `p 2^272`. A quotient past its 259 bits makes up the
    /// difference for a value that is not a multiple of the modulus.
    #[test]
    fn hinoki_rejects_a_quotient_of_272_bits() {
        only_a_width_refuses(Forged::Quotient);
    }

    /// With carries of any size, a congruence holds modulo `p` alone, as `m / m = 1` does.
    #[test]
    fn hinoki_rejects_carries_wider_than_their_column() {
        only_a_width_refuses(Forged::Carries);
    }

    /// A carry counts 2^136 in its half of a congruence. With a carry of 119 bits the half
    /// wraps around `p` once, which no smaller carry does, and a product that is false by
    /// `p` holds.
    #[test]
    fn hinoki_rejects_a_carry_of_119_bits() {
        only_a_width_refuses(Forged::Wrap);
    }

    /// `a b = t (mod m)` for a fixed `b`, with the quotient and the carries of `a`. A prover
    /// tells `told` in place of `a`, and adds `carry` to the second carry.
    #[derive(Clone)]
    struct Product {
        a: BigUint,
        b: BigUint,
        told: BigUint,
        carry: u64,
    }

    impl Circuit<pallas::Base> for Product {
        type Config = ForeignFieldConfig;
        type FloorPlanner = SimpleFloorPlanner;

        fn without_witnesses(&self) -> Self {
            self.clone()
        }

        fn configure(meta: &mut ConstraintSystem<pallas::Base>) -> Self::Config {
            ForeignFieldConfig::configure(meta, &modulus())
        }

        fn synthesize(
            &self,
            config: Self::Config,
            mut layouter: impl Layouter<pallas::Base>,
        ) -> Result<(), Error> {
            let product = &self.a * &self.b;
            let t = &product % modulus();
            let offset = BigUint::from(1u8) << QUOTIENT_OFFSET_BITS;
            let congruence = Congruence {
                products: vec![(1.into(), [split(&self.a), split(&self.b)])],
                terms: vec![((-1).into(), split(&t))],
                constant: 0.into(),
                quotient: split(&(offset + (&product - &t) / modulus())),
            };
            let (quotient, mut carries) = solve(&config, &congruence);
            carries[1] += pallas::Base::from(self.carry);
            let told = Value::known(self.told.clone());
            let a = config.witness(layouter.namespace(|| "a"), told)?;
            let b = config.constant(layouter.namespace(|| "b"), &self.b)?;
            let t = config.witness(layouter.namespace(|| "t"), Value::known(t))?;
            let witness = Value::known((quotient, carries));
            config.assign(layouter, &[(1, &a, &b)], &[(-1, &t)], 0, &witness)
        }
    }

    /// Checks that a prover who adds `added` to `a` and `carry` to the second carry breaks
    /// equation `equation` of the gate and no other, by the mock prover, and that Hinoki
    /// has no proof of it. Every cell fits its column, so no width refuses the witness.
    fn only_an_equation_refuses(b: BigUint, added: BigUint, carry: u64, equation: usize) {
        // The limbs of `a` have room for what is added to them.
        let a = ((modulus() / 3u8) >> LIMB_BITS << LIMB_BITS) + 12345u32;
        let honest = Product {
            told: a.clone(),
            a,
            b,
            carry: 0,
        };
        let forged = Product {
            told: &honest.a + added,
            carry,
            ..honest.clone()
        };
        let key = HinokiKey::from_circuit_with_separated_binary(
            ROW_LOG,
            &honest,
            b"foreign field test",
            InstanceShape::new([[InstanceValue::Field; 0]; 0]),
            BinaryCircuitBuilder::new().build().unwrap(),
            PROFILE,
        )
        .unwrap();
        let proves = |circuit: &Product| {
            let proof = key.prove_circuit_with_binary(circuit, &[], &[]);
            proof.is_ok_and(|proof| key.verify(&[], &proof))
        };
        assert!(proves(&honest));

        let prover = MockProver::run(8, &forged, vec![]).unwrap();
        let failures = prover.verify().unwrap_err();
        let [VerifyFailure::ConstraintNotSatisfied { constraint, .. }] = &failures[..] else {
            panic!("one equation refuses: {failures:?}");
        };
        let gate = (0, "foreign field congruence").into();
        assert_eq!(*constraint, (gate, equation, "").into());
        assert!(!proves(&forged), "equation {equation}");
    }

    /// The gate checks a congruence modulo `p`, and its two halves modulo 2^272. Each of the
    /// three refuses a witness that the other two accept:
    ///
    /// - With `b = 2^68`, one more in the last limb of `a` adds 2^272 to the product. The
    ///   halves and the carries are the same, and only the congruence modulo `p` is off.
    /// - A multiple of `p` is nothing modulo `p`. With `b = p`, 2^18 more in the first limb
    ///   of `a` adds 2^136 to the second half, which one more in its carry takes up, and
    ///   only the first half is off.
    /// - With `b = p`, one more in the third limb of `a` changes the second half alone.
    #[test]
    fn hinoki_rejects_what_one_equation_of_the_gate_refuses() {
        let power = |bits: usize| BigUint::from(1u8) << bits;
        only_an_equation_refuses(power(LIMB_BITS), power(3 * LIMB_BITS), 0, 0);
        only_an_equation_refuses(order(), power(18), 1, 1);
        only_an_equation_refuses(order(), power(2 * LIMB_BITS), 0, 2);
    }
}

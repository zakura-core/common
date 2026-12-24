//! Monetary values within the Orchard shielded pool.
//!
//! Values are represented in three places within the Orchard protocol:
//! - [`NoteValue`], the value of an individual note. It is an unsigned 64-bit integer
//!   (with maximum value [`MAX_NOTE_VALUE`]), and is serialized in a note plaintext.
//! - [`ValueSum`], the sum of note values within an Orchard [`Action`] or [`Bundle`].
//!   It is a signed 64-bit integer (with range [`VALUE_SUM_RANGE`]).
//! - `valueBalanceOrchard`, which is a signed 63-bit integer. This is represented
//!   by a user-defined type parameter on [`Bundle`], returned by
//!   [`Bundle::value_balance`] and [`Builder::value_balance`].
//!
//! If your specific instantiation of the Orchard protocol requires a smaller bound on
//! valid note values (for example, Zcash's `MAX_MONEY` fits into a 51-bit integer), you
//! should enforce this in two ways:
//!
//! - Define your `valueBalanceOrchard` type to enforce your valid value range. This can
//!   be checked in its `TryFrom<i64>` implementation.
//! - Define your own "amount" type for note values, and convert it to `NoteValue` prior
//!   to calling [`Builder::add_output`].
//!
//! Inside the circuit, note values are constrained to be unsigned 64-bit integers.
//!
//! # Caution!
//!
//! An `i64` is _not_ a signed 64-bit integer! The [Rust documentation] calls `i64` the
//! 64-bit signed integer type, which is true in the sense that its encoding in memory
//! takes up 64 bits. Numerically, however, `i64` is a signed 63-bit integer.
//!
//! Fortunately, users of this crate should never need to construct [`ValueSum`] directly;
//! you should only need to interact with [`NoteValue`] (which can be safely constructed
//! from a `u64`) and `valueBalanceOrchard` (which can be represented as an `i64`).
//!
//! [`Action`]: crate::action::Action
//! [`Bundle`]: crate::bundle::Bundle
//! [`Bundle::value_balance`]: crate::bundle::Bundle::value_balance
//! [`Builder::value_balance`]: crate::builder::Builder::value_balance
//! [`Builder::add_output`]: crate::builder::Builder::add_output
//! [Rust documentation]: https://doc.rust-lang.org/stable/std/primitive.i64.html

#[allow(unused_imports)]
use crate::backend::prelude::*;
use core::fmt::{self, Debug};
use core::iter::Sum;
use core::ops::{Add, RangeInclusive, Sub};

use crate::backend::pallas;
use rand::Rng;
use subtle::CtOption;

use crate::primitives::redpallas::{self, Binding};

/// Maximum note value.
pub const MAX_NOTE_VALUE: u64 = u64::MAX;

/// The valid range of the scalar multiplication used in ValueCommit^Orchard.
///
/// Defined in a note in [Zcash Protocol Spec § 4.17.4: Action Statement (Orchard)][actionstatement].
///
/// [actionstatement]: https://zips.z.cash/protocol/nu5.pdf#actionstatement
pub const VALUE_SUM_RANGE: RangeInclusive<i128> =
    -(MAX_NOTE_VALUE as i128)..=MAX_NOTE_VALUE as i128;

/// A type for balance violations in amount addition and subtraction
/// (overflow and underflow of allowed ranges).
#[derive(Debug)]
#[non_exhaustive]
pub enum BalanceError {
    /// Two values were added or subtracted, and the result overflowed the valid range for
    /// the value.
    ///
    /// Normally this range is [`VALUE_SUM_RANGE`], but when interacting with value
    /// balances it may be `i64`.
    Overflow,
}

impl fmt::Display for BalanceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Overflow => write!(f, "Orchard value operation overflowed"),
        }
    }
}

#[cfg(feature = "std")]
impl std::error::Error for BalanceError {}

/// The non-negative value of an individual Orchard note.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoteValue(u64);

impl NoteValue {
    /// The zero note value.
    ///
    /// Equivalent to `NoteValue::from_raw(0)`.
    pub const ZERO: Self = NoteValue(0);

    /// Returns the raw underlying value.
    pub fn inner(&self) -> u64 {
        self.0
    }

    /// Creates a note value from its raw numeric value.
    ///
    /// This only enforces that the value is an unsigned 64-bit integer. Callers should
    /// enforce any additional constraints on the value's valid range themselves.
    pub fn from_raw(value: u64) -> Self {
        NoteValue(value)
    }

    pub(crate) fn from_bytes(bytes: [u8; 8]) -> Self {
        NoteValue(u64::from_le_bytes(bytes))
    }

    pub(crate) fn to_bytes(self) -> [u8; 8] {
        self.0.to_le_bytes()
    }

    pub(crate) fn to_le_bits(self) -> impl Iterator<Item = bool> {
        crate::spec::leos2bsp(self.0.to_le_bytes())
    }
}

impl Sub for NoteValue {
    type Output = ValueSum;

    #[allow(clippy::suspicious_arithmetic_impl)]
    fn sub(self, rhs: Self) -> Self::Output {
        let a = self.0 as i128;
        let b = rhs.0 as i128;
        a.checked_sub(b)
            .filter(|v| VALUE_SUM_RANGE.contains(v))
            .map(ValueSum)
            .expect("u64 - u64 result is always in VALUE_SUM_RANGE")
    }
}

/// The sign of a [`ValueSum`].
#[derive(Debug)]
pub enum Sign {
    /// A non-negative [`ValueSum`].
    Positive,
    /// A negative [`ValueSum`].
    Negative,
}

/// A sum of Orchard note values.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ValueSum(i128);

impl ValueSum {
    pub(crate) fn zero() -> Self {
        // Default for i128 is zero.
        Default::default()
    }

    /// Creates a value sum from a raw i64 (which is always in range for this type).
    ///
    /// This only enforces that the value is a signed 63-bit integer. We use it internally
    /// in `Bundle::binding_validating_key`, where we are converting from the user-defined
    /// `valueBalance` type that enforces any additional constraints on the value's valid
    /// range.
    pub(crate) fn from_raw(value: i64) -> Self {
        ValueSum(value as i128)
    }

    /// Constructs a value sum from its magnitude and sign.
    pub(crate) fn from_magnitude_sign(magnitude: u64, sign: Sign) -> Self {
        Self(match sign {
            Sign::Positive => magnitude as i128,
            Sign::Negative => -(magnitude as i128),
        })
    }

    /// Splits this value sum into its magnitude and sign.
    ///
    /// This is a low-level API, requiring a detailed understanding of the
    /// [use of value balancing][orchardbalance] in the Zcash protocol to use correctly
    /// and securely. It is intended to be used in combination with the `crate::pczt`
    /// module.
    ///
    /// [orchardbalance]: https://zips.z.cash/protocol/protocol.pdf#orchardbalance
    pub fn magnitude_sign(&self) -> (u64, Sign) {
        let (magnitude, sign) = if self.0.is_negative() {
            (-self.0, Sign::Negative)
        } else {
            (self.0, Sign::Positive)
        };
        (
            u64::try_from(magnitude)
                .expect("ValueSum magnitude is in range for u64 by construction"),
            sign,
        )
    }
}

impl Add for ValueSum {
    type Output = Option<ValueSum>;

    #[allow(clippy::suspicious_arithmetic_impl)]
    fn add(self, rhs: Self) -> Self::Output {
        self.0
            .checked_add(rhs.0)
            .filter(|v| VALUE_SUM_RANGE.contains(v))
            .map(ValueSum)
    }
}

impl<'a> Sum<&'a ValueSum> for Result<ValueSum, BalanceError> {
    fn sum<I: Iterator<Item = &'a ValueSum>>(mut iter: I) -> Self {
        iter.try_fold(ValueSum(0), |acc, v| acc + *v)
            .ok_or(BalanceError::Overflow)
    }
}

impl Sum<ValueSum> for Result<ValueSum, BalanceError> {
    fn sum<I: Iterator<Item = ValueSum>>(mut iter: I) -> Self {
        iter.try_fold(ValueSum(0), |acc, v| acc + v)
            .ok_or(BalanceError::Overflow)
    }
}

impl From<i64> for ValueSum {
    /// Converts the value balance of a transaction, which always fits.
    fn from(value: i64) -> Self {
        Self::from_raw(value)
    }
}

impl TryFrom<ValueSum> for i64 {
    type Error = BalanceError;

    fn try_from(v: ValueSum) -> Result<i64, Self::Error> {
        i64::try_from(v.0).map_err(|_| BalanceError::Overflow)
    }
}

/// The blinding factor for a [`ValueCommitment`].
#[derive(Clone, Debug)]
pub struct ValueCommitTrapdoor(pallas::Scalar);

impl ValueCommitTrapdoor {
    pub(crate) fn inner(&self) -> pallas::Scalar {
        self.0
    }

    /// Constructs `ValueCommitTrapdoor` from the byte representation of a scalar.
    /// Returns a `None` [`CtOption`] if `bytes` is not a canonical representation
    /// of a Pallas scalar.
    ///
    /// This is a low-level API, requiring a detailed understanding of the
    /// [use of value commitment trapdoors][orchardbalance] in the Zcash protocol
    /// to use correctly and securely. It is intended to be used in combination
    /// with [`ValueCommitment::derive`].
    ///
    /// [orchardbalance]: https://zips.z.cash/protocol/protocol.pdf#orchardbalance
    pub fn from_bytes(bytes: [u8; 32]) -> CtOption<Self> {
        pallas::Scalar::from_repr(bytes).map(ValueCommitTrapdoor)
    }

    /// Returns the byte encoding of a `ValueCommitTrapdoor`.
    ///
    /// This is a low-level API, requiring a detailed understanding of the
    /// [use of value commitment trapdoors][orchardbalance] in the Zcash protocol
    /// to use correctly and securely. It is intended to be used in combination
    /// with the `crate::pczt` module.
    ///
    /// [orchardbalance]: https://zips.z.cash/protocol/protocol.pdf#orchardbalance
    pub fn to_bytes(&self) -> [u8; 32] {
        self.0.to_repr()
    }
}

impl Add<&ValueCommitTrapdoor> for ValueCommitTrapdoor {
    type Output = ValueCommitTrapdoor;

    fn add(self, rhs: &Self) -> Self::Output {
        ValueCommitTrapdoor(self.0 + rhs.0)
    }
}

impl<'a> Sum<&'a ValueCommitTrapdoor> for ValueCommitTrapdoor {
    fn sum<I: Iterator<Item = &'a ValueCommitTrapdoor>>(iter: I) -> Self {
        iter.fold(ValueCommitTrapdoor::zero(), |acc, cv| acc + cv)
    }
}

impl ValueCommitTrapdoor {
    /// Generates a new value commitment trapdoor.
    pub(crate) fn random(mut rng: impl Rng) -> Self {
        ValueCommitTrapdoor(pallas::Scalar::random(&mut rng))
    }

    /// Returns the zero trapdoor, which provides no blinding.
    pub(crate) fn zero() -> Self {
        ValueCommitTrapdoor(pallas::Scalar::zero())
    }

    pub(crate) fn into_bsk(self) -> redpallas::SigningKey<Binding> {
        redpallas::SigningKey::from_scalar(self.0)
    }
}

/// A commitment to a [`ValueSum`].
#[derive(Clone, Debug)]
pub struct ValueCommitment(pallas::Point);

impl Add<&ValueCommitment> for ValueCommitment {
    type Output = ValueCommitment;

    fn add(self, rhs: &Self) -> Self::Output {
        ValueCommitment(self.0 + rhs.0)
    }
}

impl Sub for ValueCommitment {
    type Output = ValueCommitment;

    fn sub(self, rhs: Self) -> Self::Output {
        ValueCommitment(self.0 - rhs.0)
    }
}

impl Sum for ValueCommitment {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(ValueCommitment(pallas::Point::identity()), |acc, cv| {
            acc + &cv
        })
    }
}

impl<'a> Sum<&'a ValueCommitment> for ValueCommitment {
    fn sum<I: Iterator<Item = &'a ValueCommitment>>(iter: I) -> Self {
        iter.fold(ValueCommitment(pallas::Point::identity()), |acc, cv| {
            acc + cv
        })
    }
}

impl ValueCommitment {
    /// Derives a `ValueCommitment` by $\mathsf{ValueCommit^{Orchard}}$.
    ///
    /// Defined in [Zcash Protocol Spec § 5.4.8.3: Homomorphic Pedersen commitments (Sapling and Orchard)][concretehomomorphiccommit].
    ///
    /// [concretehomomorphiccommit]: https://zips.z.cash/protocol/nu5.pdf#concretehomomorphiccommit
    #[allow(non_snake_case)]
    #[cfg(feature = "backend-sensei")]
    pub fn derive(value: ValueSum, rcv: ValueCommitTrapdoor) -> Self {
        let magnitude = u64::try_from(value.0.abs()).expect("value must be in valid range");
        ValueCommitment(sensei::primitives::protocol::value_commitment(
            magnitude,
            value.0.is_negative(),
            rcv.0,
        ))
    }
    #[cfg(feature = "backend-halo2")]
    /// Derives a value commitment from the net value and its trapdoor.
    #[allow(non_snake_case)]
    pub fn derive(value: ValueSum, rcv: ValueCommitTrapdoor) -> Self {
        use crate::constants::fixed_bases::{value_commit_r, value_commit_v};
        let V = value_commit_v::generator();
        let R = value_commit_r::generator();
        let abs_value = u64::try_from(value.0.abs()).expect("value must be in valid range");

        let value = if value.0.is_negative() {
            -pallas::Scalar::from(abs_value)
        } else {
            pallas::Scalar::from(abs_value)
        };

        ValueCommitment(V * value + R * rcv.0)
    }

    /// Derives the commitment to a public `value` with a zero trapdoor.
    ///
    /// This equals `derive(value, ValueCommitTrapdoor::zero())`, the term a bundle's
    /// value balance contributes to its binding validating key.
    ///
    /// # Security
    ///
    /// This may run in variable time with respect to `value`. **`value` must be public.**
    /// Use [`ValueCommitment::derive`] for a note's value.
    #[cfg(feature = "backend-sensei")]
    pub fn derive_public(value: ValueSum) -> Self {
        let magnitude = u64::try_from(value.0.abs()).expect("value must be in valid range");
        let commitment = sensei::primitives::generators::FixedGenerator::ValueCommitV
            .multiply(&pallas::Scalar::from(magnitude));
        ValueCommitment(if value.0.is_negative() {
            -commitment
        } else {
            commitment
        })
    }

    /// Derives the commitment to a public `value` with a zero trapdoor.
    ///
    /// This equals `derive(value, ValueCommitTrapdoor::zero())`, the term a bundle's
    /// value balance contributes to its binding validating key.
    ///
    /// # Security
    ///
    /// This runs in variable time with respect to `value`. **`value` must be public.**
    /// Use [`ValueCommitment::derive`] for a note's value.
    #[cfg(feature = "backend-halo2")]
    pub fn derive_public(value: ValueSum) -> Self {
        use crate::backend::pasta_curves::arithmetic::CurveAffine;
        use crate::constants::fixed_bases::value_commit_v::{
            PUBLIC_VALUE_MAGNITUDES, PUBLIC_VALUE_MULTIPLES, PUBLIC_VALUE_WINDOW_BITS,
        };

        let magnitude = u64::try_from(value.0.abs()).expect("value must be in valid range");
        // Recode the magnitude into signed 6-bit digits and add the embedded
        // multiple of `V` for each nonzero digit: no doublings, and a fee-sized
        // value balance touches about three windows.
        let mut commitment = pallas::Point::identity();
        let mut carry = 0;
        for (window, multiples) in PUBLIC_VALUE_MULTIPLES.iter().enumerate() {
            let shift = window * PUBLIC_VALUE_WINDOW_BITS;
            let mut digit = ((magnitude >> shift) & ((1 << PUBLIC_VALUE_WINDOW_BITS) - 1)) + carry;
            // Digits above the midpoint borrow from the next window.
            let negative = digit > PUBLIC_VALUE_MAGNITUDES as u64;
            if negative {
                digit = (1 << PUBLIC_VALUE_WINDOW_BITS) - digit;
                carry = 1;
            } else {
                carry = 0;
            }
            if digit == 0 {
                continue;
            }
            // `digit` is at most `PUBLIC_VALUE_MAGNITUDES`, and the embedded
            // coordinates are pinned on-curve by the table's test.
            let (x, y) = multiples[digit as usize - 1];
            let multiple = <pallas::Affine as CurveAffine>::from_xy_unchecked(x, y);
            if negative {
                commitment -= multiple;
            } else {
                commitment += multiple;
            }
        }
        debug_assert_eq!(carry, 0, "a 64-bit magnitude fits in the embedded windows");
        // A negative value negates the product rather than multiplying by a
        // full-width negated scalar.
        ValueCommitment(if value.0.is_negative() {
            -commitment
        } else {
            commitment
        })
    }

    pub(crate) fn into_bvk(self) -> redpallas::VerificationKey<Binding> {
        redpallas::VerificationKey::from_point(self.0)
    }

    /// Wraps an already-decoded Pallas point.
    #[cfg(feature = "backend-halo2")]
    pub(crate) fn from_point(point: pallas::Point) -> Self {
        ValueCommitment(point)
    }

    /// Deserialize a value commitment from its byte representation
    pub fn from_bytes(bytes: &[u8; 32]) -> CtOption<ValueCommitment> {
        pallas::Point::from_bytes(bytes).map(ValueCommitment)
    }

    /// Serialize this value commitment to its canonical byte representation.
    pub fn to_bytes(&self) -> [u8; 32] {
        self.0.to_bytes()
    }

    /// The committed Pallas point.
    pub(crate) fn point(&self) -> pallas::Point {
        self.0
    }

    /// x-coordinate of this value commitment.
    pub(crate) fn x(&self) -> pallas::Base {
        if self.0 == pallas::Point::identity() {
            pallas::Base::zero()
        } else {
            *self.0.to_affine().coordinates().unwrap().x()
        }
    }

    /// y-coordinate of this value commitment.
    pub(crate) fn y(&self) -> pallas::Base {
        if self.0 == pallas::Point::identity() {
            pallas::Base::zero()
        } else {
            *self.0.to_affine().coordinates().unwrap().y()
        }
    }
}

/// Generators for property testing.
#[cfg(any(test, feature = "test-dependencies"))]
#[cfg_attr(docsrs, doc(cfg(feature = "test-dependencies")))]
pub mod testing {
    use crate::backend::pallas;
    #[allow(unused_imports)]
    use crate::backend::prelude::*;
    use proptest::prelude::*;

    use super::{MAX_NOTE_VALUE, NoteValue, VALUE_SUM_RANGE, ValueCommitTrapdoor, ValueSum};

    prop_compose! {
        /// Generate an arbitrary Pallas scalar.
        pub(crate) fn arb_scalar()(bytes in prop::array::uniform32(0u8..)) -> pallas::Scalar {
            // Instead of rejecting out-of-range bytes, let's reduce them.
            let mut buf = [0; 64];
            buf[..32].copy_from_slice(&bytes);
            pallas::Scalar::from_uniform_bytes(&buf)
        }
    }

    prop_compose! {
        /// Generate an arbitrary [`ValueSum`] in the range of valid Zcash values.
        pub fn arb_value_sum()(value in VALUE_SUM_RANGE) -> ValueSum {
            ValueSum(value)
        }
    }

    prop_compose! {
        /// Generate an arbitrary [`ValueSum`] in the range of valid Zcash values.
        pub fn arb_value_sum_bounded(bound: NoteValue)(value in -(bound.0 as i128)..=(bound.0 as i128)) -> ValueSum {
            ValueSum(value)
        }
    }

    prop_compose! {
        /// Generate an arbitrary ValueCommitTrapdoor
        pub fn arb_trapdoor()(rcv in arb_scalar()) -> ValueCommitTrapdoor {
            ValueCommitTrapdoor(rcv)
        }
    }

    prop_compose! {
        /// Generate an arbitrary value in the range of valid nonnegative Zcash amounts.
        pub fn arb_note_value()(value in 0u64..MAX_NOTE_VALUE) -> NoteValue {
            NoteValue(value)
        }
    }

    prop_compose! {
        /// Generate an arbitrary value in the range of valid positive Zcash amounts
        /// less than a specified value.
        pub fn arb_note_value_bounded(max: u64)(value in 0u64..max) -> NoteValue {
            NoteValue(value)
        }
    }

    prop_compose! {
        /// Generate an arbitrary value in the range of valid positive Zcash amounts
        /// less than a specified value.
        pub fn arb_positive_note_value(max: u64)(value in 1u64..max) -> NoteValue {
            NoteValue(value)
        }
    }
}

#[cfg(test)]
mod tests {
    #[allow(unused_imports)]
    use crate::backend::prelude::*;
    use proptest::prelude::*;

    use super::{
        BalanceError, MAX_NOTE_VALUE, NoteValue, ValueCommitTrapdoor, ValueCommitment, ValueSum,
        testing::{arb_note_value_bounded, arb_trapdoor, arb_value_sum_bounded},
    };
    use crate::primitives::redpallas;

    #[test]
    fn every_value_balance_converts_to_a_value_sum_and_back() {
        for balance in [i64::MIN, -1, 0, 1, i64::MAX] {
            assert_eq!(i64::try_from(ValueSum::from(balance)).ok(), Some(balance));
        }
    }

    proptest! {
        #[test]
        fn bsk_consistent_with_bvk(
            values in (1usize..10).prop_flat_map(|n_values|
                arb_note_value_bounded(MAX_NOTE_VALUE / n_values as u64).prop_flat_map(move |bound|
                    prop::collection::vec((arb_value_sum_bounded(bound), arb_trapdoor()), n_values)
                )
            )
        ) {
            let value_balance = values
                .iter()
                .map(|(value, _)| value)
                .sum::<Result<ValueSum, BalanceError>>()
                .expect("we generate values that won't overflow");

            let bsk = values
                .iter()
                .map(|(_, rcv)| rcv)
                .sum::<ValueCommitTrapdoor>()
                .into_bsk();

            let bvk = (values
                .into_iter()
                .map(|(value, rcv)| ValueCommitment::derive(value, rcv))
                .sum::<ValueCommitment>()
                - ValueCommitment::derive(value_balance, ValueCommitTrapdoor::zero()))
            .into_bvk();

            assert_eq!(redpallas::VerificationKey::from(&bsk), bvk);
        }

        #[test]
        fn derive_public_matches_derive_with_zero_trapdoor(
            value in arb_value_sum_bounded(NoteValue::from_raw(MAX_NOTE_VALUE)),
        ) {
            assert_eq!(
                ValueCommitment::derive_public(value).to_bytes(),
                ValueCommitment::derive(value, ValueCommitTrapdoor::zero()).to_bytes(),
            );
        }
    }

    #[test]
    fn derive_public_matches_derive_at_range_edges() {
        let edges = [
            0,
            1,
            -1,
            2,
            -2,
            i128::from(u64::MAX),
            -i128::from(u64::MAX),
            i128::from(i64::MIN),
            i128::from(i64::MAX),
        ];
        for raw in edges {
            let value = ValueSum(raw);
            assert_eq!(
                ValueCommitment::derive_public(value).to_bytes(),
                ValueCommitment::derive(value, ValueCommitTrapdoor::zero()).to_bytes(),
                "value {raw}",
            );
        }
    }

    /// Small and fee-sized balances, and magnitudes around every 6-bit window
    /// boundary of the embedded multiples, where signed digits carry into the
    /// next window.
    #[test]
    fn derive_public_matches_derive_at_window_boundaries() {
        let small = 0..=300u64;
        let fees = [1_000, 10_000, 50_000, 100_000, 2_100_000_000_000_000];
        let boundaries = (1..=10).flat_map(|window| {
            let shift = 6 * window;
            let top = 1u64 << shift;
            let half = 1u64 << (shift - 1);
            [top - 1, top, top + 1, half - 1, half, half + 1, top | half]
        });
        for magnitude in small.chain(fees).chain(boundaries) {
            for raw in [i128::from(magnitude), -i128::from(magnitude)] {
                let value = ValueSum(raw);
                assert_eq!(
                    ValueCommitment::derive_public(value).to_bytes(),
                    ValueCommitment::derive(value, ValueCommitTrapdoor::zero()).to_bytes(),
                    "value {raw}",
                );
            }
        }
    }
}

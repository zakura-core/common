//! Version 1 of `compile/assembled`, at the boundary after selector compression.
//!
//! The header is ASCII `HAS1`. All integers are little endian. Counts, indices
//! and widths are u64 unless marked otherwise. Each list starts with its count.
//! A field element is the 32 canonical bytes of a Pallas base-field element.
//! The following records appear in order:
//!
//! - rows, usable rows (start, exclusive end), advice count, instance count
//! - fixed columns, each a list of field values followed by a list of u32
//!   indices into those values; remaining physical rows have value zero
//! - (advice column, required width) pairs
//! - delegated advice columns, each (column, context byte list, optional exact
//!   width). The option uses a u8 tag, 0 absent or 1 followed by the width.
//! - assigned delegated cells as (advice column, row) pairs
//! - copy columns as (u8 kind, index), with fixed=1, advice=2, instance=3
//! - permutation column and row counts, then named cells in column-major order
//!   as (source u32, successor u32). Each is column position × permutation rows
//!   + row. A cell absent from the list is its own successor.
//! - gate polynomials in assembly order, then lookups; each lookup has three
//!   lists: input expressions, table expressions and key positions
//! - the candidate bindings passed to the field compiler, as (advice column,
//!   row, bit width) triples in the caller's order
//!
//! Expressions use prefix notation. Tags 0 through 7 denote literal(field),
//! fixed/advice/instance queries(column, signed i32 rotation), negate(expr),
//! add(left,right), multiply(left,right), and scale(field,expr). Tag 8 means a
//! residual selector occurred; a checker must reject such an assembly. No
//! selector identity is used by the compiler after the selectors are compressed.

use alloc::vec::Vec;

use ff::PrimeField;
use halo2_proofs::plonk::{Any, Expression, backend::Assembled};
use pasta_curves::pallas::Base as Fp;

use crate::CellAddress;

fn number(bytes: &mut Vec<u8>, value: usize) {
    bytes.extend_from_slice(&(value as u64).to_le_bytes());
}

fn kind(column: Any) -> u8 {
    match column {
        Any::Fixed => 1,
        Any::Advice => 2,
        Any::Instance => 3,
    }
}

fn query(bytes: &mut Vec<u8>, column: Any, index: usize, rotation: i32) {
    bytes.push(kind(column));
    number(bytes, index);
    bytes.extend_from_slice(&rotation.to_le_bytes());
}

fn expression(bytes: &mut Vec<u8>, expr: &Expression<Fp>) {
    match expr {
        Expression::Constant(value) => {
            bytes.push(0);
            bytes.extend_from_slice(&value.to_repr());
        }
        Expression::Fixed(q) => query(bytes, Any::Fixed, q.column_index(), q.rotation().0),
        Expression::Advice(q) => query(bytes, Any::Advice, q.column_index(), q.rotation().0),
        Expression::Instance(q) => query(bytes, Any::Instance, q.column_index(), q.rotation().0),
        Expression::Negated(inner) => {
            bytes.push(4);
            expression(bytes, inner);
        }
        Expression::Sum(left, right) => {
            bytes.push(5);
            expression(bytes, left);
            expression(bytes, right);
        }
        Expression::Product(left, right) => {
            bytes.push(6);
            expression(bytes, left);
            expression(bytes, right);
        }
        Expression::Scaled(inner, scale) => {
            bytes.push(7);
            bytes.extend_from_slice(&scale.to_repr());
            expression(bytes, inner);
        }
        Expression::Selector(_) => bytes.push(8),
    }
}

pub(crate) fn assembled(data: &Assembled<Fp>, bindings: &[(CellAddress, usize)]) {
    let mut bytes = b"HAS1".to_vec();
    number(&mut bytes, data.rows);
    number(&mut bytes, data.usable_rows.start);
    number(&mut bytes, data.usable_rows.end);
    number(&mut bytes, data.num_advice_columns());
    number(&mut bytes, data.num_instance_columns());

    number(&mut bytes, data.fixed.len());
    for column in &data.fixed {
        number(&mut bytes, column.values().len());
        for value in column.values() {
            bytes.extend_from_slice(&value.to_repr());
        }
        number(&mut bytes, column.places().len());
        for place in column.places() {
            bytes.extend_from_slice(&place.to_le_bytes());
        }
    }
    number(&mut bytes, data.advice_widths().count());
    for (column, width) in data.advice_widths() {
        number(&mut bytes, column);
        number(&mut bytes, width);
    }
    number(&mut bytes, data.binary_bound_advice().count());
    for column in data.binary_bound_advice() {
        number(&mut bytes, column);
        let context = data
            .binary_binding_context(column)
            .expect("configured binary advice");
        number(&mut bytes, context.len());
        bytes.extend_from_slice(context);
        if let Some(width) = data.binary_binding_exact_width(column) {
            bytes.push(1);
            number(&mut bytes, width);
        } else {
            bytes.push(0);
        }
    }
    number(&mut bytes, data.binary_bound_cells.len());
    for &(column, row) in &data.binary_bound_cells {
        number(&mut bytes, column);
        number(&mut bytes, row);
    }
    let columns = data.copy_columns();
    number(&mut bytes, columns.len());
    for (column, index) in columns {
        bytes.push(kind(column));
        number(&mut bytes, index);
    }
    let copies = data.copy_cycles();
    number(&mut bytes, copies.columns());
    number(&mut bytes, copies.rows());
    number(&mut bytes, copies.named().count());
    for cell in copies.named() {
        let successor = copies.next(cell.0, cell.1);
        // CopyCycles::new checks that the entire permutation fits in u32.
        for (column, row) in [cell, successor] {
            let place = (column * copies.rows() + row) as u32;
            bytes.extend_from_slice(&place.to_le_bytes());
        }
    }
    number(&mut bytes, data.gate_polynomials().count());
    for gate in data.gate_polynomials() {
        expression(&mut bytes, gate);
    }
    number(&mut bytes, data.lookups().len());
    for lookup in data.lookups() {
        for exprs in [&lookup.input_expressions, &lookup.table_expressions] {
            number(&mut bytes, exprs.len());
            for expr in exprs {
                expression(&mut bytes, expr);
            }
        }
        number(&mut bytes, lookup.key_positions.len());
        for &position in &lookup.key_positions {
            number(&mut bytes, position);
        }
    }
    number(&mut bytes, bindings.len());
    for &((column, row), width) in bindings {
        number(&mut bytes, column);
        number(&mut bytes, row);
        number(&mut bytes, width);
    }
    crate::trace::record("compile/assembled", &bytes);
}

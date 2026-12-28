//! The order of the products of a relation.
//!
//! This is apart from the compiler, so that it can be done beside what
//! else the compiler does last, which reads and writes none of it.

use alloc::{vec, vec::Vec};

use super::{BitProduct, Product, ProductGroup, WitnessProduct, offset};

/// The products of a relation that is being compiled, and what names them.
pub(super) struct Products<'a> {
    /// The degree of each product.
    pub(super) degrees: &'a [u32],
    pub(super) factored: bool,
    pub(super) products: &'a mut Vec<Product>,
    pub(super) factor_bounds: &'a mut Vec<u32>,
    pub(super) groups: &'a mut Vec<ProductGroup>,
    pub(super) witness: &'a mut Vec<WitnessProduct>,
}

impl Products<'_> {
    /// Sort the products by degree for the factored gate sumcheck, and
    /// group them and their factor bounds by it. The witness polynomials
    /// name products by index, so they follow.
    pub(super) fn order(self) {
        let degrees = self.degrees;
        let mut order: Vec<_> = (0..offset(degrees.len())).collect();
        if self.factored {
            order.sort_by_key(|&product| degrees[product as usize]);
        }
        // Where each product's bounds are while the products are in the
        // order the gates emitted them.
        let starts: Vec<_> = degrees
            .iter()
            .scan(0, |next, degree| {
                let start = *next;
                *next += degree + 1;
                Some(start)
            })
            .collect();
        let mut products = Vec::with_capacity(order.len());
        let mut bounds = Vec::with_capacity(self.factor_bounds.len());
        let mut moved = vec![WitnessProduct::default(); order.len()];
        for (to, &from) in (0..).zip(&order) {
            let degree = degrees[from as usize];
            let at = WitnessProduct {
                product: to,
                bounds: offset(bounds.len()),
                degree,
            };
            match self.groups.last_mut() {
                Some(group) if group.degree == degree => group.products.end = to + 1,
                _ => self.groups.push(ProductGroup {
                    degree,
                    products: to..to + 1,
                    bounds: at.bounds,
                }),
            }
            let start = starts[from as usize] as usize;
            bounds.extend_from_slice(&self.factor_bounds[start..=start + degree as usize]);
            products.push(self.products[from as usize]);
            moved[from as usize] = at;
        }
        *self.products = products;
        *self.factor_bounds = bounds;
        self.groups.shrink_to_fit();
        for product in self.witness {
            *product = moved[product.product as usize];
        }
    }
}

/// Sort the bit products by their shared right factor.
pub(super) fn order_bit_products(bit_products: &mut [BitProduct]) {
    bit_products.sort_unstable_by_key(|p| (p.right, p.equation));
}

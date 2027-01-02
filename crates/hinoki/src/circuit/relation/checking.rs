//! Evaluate the compiled constraints for tests.
use super::*;

/// Bit `i` of what a binary wire is bound to: a cell, or the constant that it holds.
#[cfg(feature = "test-check")]
fn bound_bit(bits: &BoundBits, packed: &Packed, i: usize) -> bool {
    match bits {
        BoundBits::Cell(slot) => i < slot.width() && packed.bit(slot.bit() + i),
        BoundBits::Constant(value) => value[i / 8] >> (i % 8) & 1 != 0,
    }
}

impl Relation {
    /// The equations that the values do not satisfy.
    pub(super) fn failing(&self, values: &[Fp], instance: &[&[Fp]]) -> Vec<usize> {
        let mut equations = self
            .equations
            .iter()
            .map(|equation| {
                self.coefficient(equation.constant)
                    + linear_value(self.terms(&equation.linear), values)
            })
            .collect::<Vec<_>>();
        for &(equation, cell) in &self.public {
            equations[equation] -= self.public_cell(instance, cell);
        }
        for (product, factors) in self.product_runs().flat_map(|run| run.iter()) {
            equations[product.equation as usize] += factors
                .fold(self.coefficient(product.coefficient), |value, form| {
                    value * linear_value(self.terms(&form), values)
                });
        }
        for product in &self.bit_products {
            equations[product.equation as usize] += values[product.left as usize]
                * values[product.right as usize]
                - values[product.output as usize];
        }
        for selection in &self.selections {
            selection.evaluate(&mut equations, values);
        }
        (0..equations.len())
            .filter(|&equation| equations[equation] != Fp::ZERO)
            .collect()
    }

    /// Check a witness that [`Self::witness_from_advice`] assembled, reading each value
    /// from the bits that a proof would commit to.
    ///
    /// The gates of the binary circuit hold in it already, because the assembly evaluates
    /// them. What is left are the equations of the field side, and the bindings of its
    /// cells to binary wires. Those are equations too, unless the relation places the
    /// binary witness apart. Then the opening checks them, one bit at a time.
    #[cfg(feature = "test-check")]
    pub(crate) fn check_witness(
        &self,
        witness: &Witness,
        instance: &[&[Fp]],
    ) -> Result<(), String> {
        self.check_equations(witness, instance)?;
        let (packed, _, _) = witness;
        if let Some(placement) = &self.separated_binary {
            for &[a, b, c] in &placement.lookup_products {
                if packed.bit(c as usize) != (packed.bit(a as usize) & packed.bit(b as usize)) {
                    return Err("binary lookup product does not hold".into());
                }
            }
            for (index, binding) in placement.bindings.iter().enumerate() {
                let holds = (0..binding.width).all(|i| {
                    packed.bit(placement.address(binding.start + i))
                        == bound_bit(&binding.bits, packed, i)
                });
                if !holds {
                    return Err(format!("binding {index} of a cell does not hold"));
                }
            }
        }
        Ok(())
    }

    /// Check the equations of the relation alone.
    #[cfg(feature = "test-check")]
    pub(crate) fn check_equations(
        &self,
        (packed, _, _): &Witness,
        instance: &[&[Fp]],
    ) -> Result<(), String> {
        let values = (self.slots.iter())
            .map(|slot| slot.read(packed))
            .collect::<Vec<_>>();
        match self.failing(&values, instance).as_slice() {
            [] => Ok(()),
            [first, rest @ ..] => Err(format!(
                "equation {first} of the relation and {} more do not hold",
                rest.len()
            )),
        }
    }

    /// The inputs of the binary circuit, each that is bound to a cell with the bit of that
    /// cell in `witness`.
    #[cfg(feature = "test-check")]
    pub(crate) fn inputs_from_cells(
        &self,
        (packed, _, _): &Witness,
        inputs: &[bool],
    ) -> Result<Vec<bool>, String> {
        let placement = (self.separated_binary.as_ref())
            .ok_or("only a separated binary witness has a list of bindings")?;
        let mut wires = vec![None; self.binary.bit_count()];
        for (input, &wire) in self.binary.inputs.iter().enumerate() {
            wires[wire as usize] = Some(input);
        }
        let mut inputs = inputs.to_vec();
        for binding in &placement.bindings {
            for i in 0..binding.width {
                if let Some(input) = wires[binding.start + i] {
                    inputs[input] = bound_bit(&binding.bits, packed, i);
                }
            }
        }
        Ok(inputs)
    }
}

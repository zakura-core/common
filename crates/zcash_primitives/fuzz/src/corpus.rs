//! The seed corpus: a few inputs per target that reach each template and edit, so a fresh
//! run starts from valid spends rather than from empty inputs.

pub fn seeds() -> Vec<(&'static str, Vec<(String, Vec<u8>)>)> {
    let mut script = Vec::new();
    for template in 0u8..8 {
        for fill in [0x07u8, 0x17, 0x05, 0x02, 0x48] {
            let mut bytes = vec![template];
            bytes.extend(std::iter::repeat_n(fill, 48));
            script.push((format!("t{template}-f{fill:02x}"), bytes));
        }
    }
    let mut spend = Vec::new();
    for base in [0u8, 1, 2, 3, 7, 42] {
        // No edits, edits after signing only, and edits before signing as well.
        spend.push((format!("b{base}-clean"), vec![base, 1]));
        for edit in 0u8..30 {
            spend.push((
                format!("b{base}-e{edit:02}"),
                vec![base, 1, 1, 0, edit, 3, 5, 7, 11],
            ));
        }
        spend.push((
            format!("b{base}-before"),
            vec![base, 0, 1, 0, 21, 0, 0, 2, 1, 1],
        ));
    }
    let mut address = Vec::new();
    for kind in 0u8..12 {
        for fill in [0x00u8, 0x01, 0x5a, 0xff] {
            let mut bytes = vec![kind];
            bytes.extend(std::iter::repeat_n(fill, 40));
            address.push((format!("k{kind}-f{fill:02x}"), bytes));
        }
    }
    vec![
        ("pq_script", script),
        ("pq_spend", spend),
        ("pq_address", address),
    ]
}

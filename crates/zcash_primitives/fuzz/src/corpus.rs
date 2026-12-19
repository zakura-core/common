//! The seed corpus: a few inputs per target that reach each template and edit, so a fresh
//! run starts from valid spends rather than from empty inputs.

/// Named seed inputs.
pub type Seeds = Vec<(String, Vec<u8>)>;

/// The seeds of every target, by target name.
pub fn seeds() -> Vec<(&'static str, Seeds)> {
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
    // Both signing paths, with one to three inputs, good and broken answers.
    let mut wallet = Vec::new();
    for path in 0u8..2 {
        for inputs in 0u8..3 {
            for answers in [0x00u8, 0x0f, 0x31, 0x52, 0x73, 0x94, 0x05] {
                let mut bytes = vec![path, 5, inputs];
                for index in 0..=inputs {
                    bytes.push(index); // signing key
                    bytes.extend_from_slice(&5_000_000u32.to_le_bytes());
                    bytes.extend_from_slice(&[index; 32]); // previous transaction
                    bytes.push(0); // output index
                }
                bytes.extend_from_slice(&[1, 0]); // no legacy payment, change key zero
                bytes.extend_from_slice(&0u32.to_le_bytes()); // lock-time shift selector
                for _ in 0..=inputs {
                    bytes.push(answers);
                    if answers == 0x52 {
                        bytes.extend_from_slice(&7u16.to_le_bytes()); // bit to flip
                    }
                }
                bytes.push(2); // submit the answers in order
                wallet.push((format!("p{path}-i{inputs}-a{answers:02x}"), bytes));
            }
        }
    }
    // Shared signing chooses one key before reading the two or three coins.
    for path in [2u8, 3] {
        for count in [2u8, 3] {
            for answer in [0x0f, 0x31] {
                let mut bytes = vec![path, 5, count - 2, 1];
                for index in 0..count {
                    bytes.extend_from_slice(&(5_000_000 + u32::from(index)).to_le_bytes());
                    bytes.extend([index; 32]);
                    bytes.push(0);
                }
                bytes.extend([1, 0, 0, 0, 0, 0, answer]); // change only, no lock-time shift
                if path == 3 {
                    bytes.extend([count - 1, count % 2]); // which markers to retain
                } else {
                    bytes.push(2); // submit in order
                }
                wallet.push((format!("shared-p{path}-n{count}-a{answer:02x}"), bytes));
            }
        }
    }
    vec![
        ("pq_script", script),
        ("pq_spend", spend),
        ("pq_address", address),
        ("pq_wallet", wallet),
    ]
}

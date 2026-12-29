//! Each full test writes its own result after checking every requirement.
//! Separate files let the tests run concurrently in any order.

use std::{env, fs, path::PathBuf};

pub fn report(file: &str, reached: impl serde::Serialize) {
    if let Some(directory) = env::var_os("PQ_MODEL_REPORT_DIR") {
        let bytes = serde_json::to_vec(&reached).expect("serialize the coverage report");
        fs::write(PathBuf::from(directory).join(file), bytes).expect("write the coverage report");
    }
}

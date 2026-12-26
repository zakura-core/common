//! Capture only completed cases. Each test owns its file so parallel tests
//! cannot interleave records. Failed or shrinking runs never publish a file.
use alloc::{string::ToString, vec::Vec};
use core::{
    cell::RefCell,
    fmt::{Debug, Display},
    panic::Location,
};
use serde_json::{Value, json};

pub(super) struct Case(Option<Vec<Value>>);

impl Case {
    #[track_caller]
    pub(super) fn expect<T: Display + Debug + PartialEq>(
        &mut self,
        id: &str,
        claim: &str,
        example: &str,
        expected: T,
        observed: T,
    ) {
        assert_eq!(expected, observed, "{claim} {example}");
        let Some(rows) = &mut self.0 else { return };
        rows.push(json!({
            "id": id, "claim": claim, "line": Location::caller().line(),
            "example": example, "expected": expected.to_string(), "observed": observed.to_string()
        }));
    }

    pub(super) fn skip(&mut self, id: &str, reason: &str) {
        if let Some(rows) = &mut self.0 {
            rows.push(json!({"id": id, "skipped": reason}));
        }
    }
}

#[derive(Default)]
pub(super) struct Run(RefCell<Vec<Vec<Value>>>);

impl Run {
    pub(super) fn record(&self, property: impl FnOnce(&mut Case)) {
        let mut case = Case(std::env::var_os("PQ_PROPERTY_DIR").map(|_| Vec::new()));
        property(&mut case);
        if let Some(rows) = case.0 {
            self.0.borrow_mut().push(rows);
        }
    }

    pub(super) fn finish(self, name: &str, seed: Option<u64>, cases: u32) {
        let Some(dir) = std::env::var_os("PQ_PROPERTY_DIR") else {
            return;
        };
        let samples = self.0.into_inner();
        assert_eq!(samples.len(), cases as usize);
        let test = name.rsplit("::").next().unwrap();
        let path = std::path::PathBuf::from(dir).join(format!("{test}.json"));
        let file = std::fs::File::create_new(path).unwrap();
        serde_json::to_writer(
            file,
            &json!({
                "test": name, "seed": seed, "cases": cases, "samples": samples
            }),
        )
        .unwrap();
    }
}

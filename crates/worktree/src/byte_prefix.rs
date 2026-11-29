//! Verified byte prefix shared by owner publication and worktree rebind.
use vstd::prelude::*;
verus! {
pub open spec fn prefix(actual: Seq<u8>, expected: Seq<u8>) -> bool {
    expected.len() <= actual.len()
        && forall|i: int| 0 <= i < expected.len() ==> actual[i] == expected[i]
}

pub fn has_prefix(actual: &[u8], expected: &[u8]) -> (matches: bool)
    ensures matches <==> prefix(actual@, expected@),
{
    if actual.len() < expected.len() { return false; }
    let mut i = 0;
    while i < expected.len()
        invariant
            expected.len() <= actual.len(),
            0 <= i <= expected.len(),
            forall|j: int| 0 <= j < i ==> actual[j] == expected[j],
        decreases expected.len() - i,
    {
        if actual[i] != expected[i] { return false; }
        i += 1;
    }
    true
}

}

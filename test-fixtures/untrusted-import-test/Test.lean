import OleanLoader

/-!
This file is **expected to fail elaboration**.

`untrusted_import BadModule` should be rejected because `BadModule.olean`
is the synthesised bad-nat fixture: it contains a `defnInfo` constant whose
`value` is `Expr.lit (Literal.natVal fakeNat)` where `fakeNat` is a heap
object with tag=1 (a constructor) instead of tag=250 (mpz) or a scalar.

OleanLoader's Layer 2 shape-check catches this at `validateNat` and returns
`typeError`, so `untrusted_import` throws before any constant is added to
the environment.

Setup: the integration test script copies `bad-nat.olean` to
`.lake/build/lib/BadModule.olean` so that `findOLean BadModule` resolves
to it during Lake elaboration of this file.
-/
untrusted_import BadModule

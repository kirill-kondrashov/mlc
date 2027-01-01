Vendored from [measurable-riemann-mapping](https://github.com/kirill-kondrashov/measurable-riemann-mapping/tree/14c8d9aab9348704e66eb72d4763a538a71a23ac) at 14c8d9aab9348704e66eb72d4763a538a71a23ac. See README.md for upstream commits and port changes, LICENSE and LICENSE-carleson for the Apache 2.0 licences.

Local compatibility change on 2026-12-29 in Carleson/ToMathlib/Misc.lean
makes ENNReal.rpow_le_rpow_of_nonpos private. Tau Ceti exports the same
name with the hypotheses in reverse order. Only this file uses the local proof.

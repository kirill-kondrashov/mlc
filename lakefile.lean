import Lake
open Lake DSL

package mlc where
  -- The sources are ordinary (non-`module`) files; Mathlib and Tau Ceti use the module system, and Lake
  -- would warn at every import of theirs. The option is not part of the build trace: it rebuilds nothing.
  allowNonModules := true

-- The aggregator `Mlc/GridCertified.lean` has thousands of generated commands, and
-- elaborating them overflows the default thread stack of 8 MB. `weakLeanArgs` stay
-- out of the build trace, so changing the stack size rebuilds no module.
@[default_target]
lean_lib Mlc where
  weakLeanArgs := #["--tstack=65536"]

/-- The Yoccoz theorem package, vendored from `kirill-kondrashov/yoccoz-theorem` (to be moved back
to that repository once the programme is done). -/
lean_lib Yoccoz

/-- Girving's formalization of the Böttcher map and the connectedness of the Multibrot sets, vendored
from `girving/ray` at commit 75d38a90 (Apache License 2.0, see `Ray/LICENSE`) and ported to the
Lean/Mathlib version of this repository. -/
lean_lib Ray where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`linter.docPrime, false⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`experimental.module, true⟩
  ]

/-- Independent results on the necklace statement. -/
lean_lib MlcUnconditional

/-- The search program of the certified grid (`scripts/grid_hints.lean`), compiled natively. -/
lean_exe gridhints where
  root := `scripts.grid_hints

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"


/-- Tau Ceti, the AI-written library downstream of Mathlib (Apache License 2.0). The tag is the one of
our toolchain and pins the Mathlib revision of our manifest, so the two are updated together. Only the
modules that `Mlc/Foundations/FCara*.lean`, `FWindJordanFull.lean` and
`Mlc/Research/Wave/WT1AgmGauss.lean` import are built. -/
require TauCeti from git
  "https://github.com/TauCetiProject/TauCeti" @ "v4.36.0"

/-- The Li--Luo and Carleson port for Lean 4.36, included locally. -/
require «measurable-riemann-mapping» from "vendor/measurable-riemann-mapping"

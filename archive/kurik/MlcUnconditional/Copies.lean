import MLC.BdG
import MlcUnconditional.Transplant

/-!
# The little copies of `M`

The tuning data of the external proof for `M` itself, with the facts on them that do not concern their size:

* `litRen`: the renormalizations of `f_c` are the little copies that contain `c` (Douady and Hubbard, Milnor, McMullen);
* `tuning`: the main components of the copies are images of the disc under univalent maps, and no copy meets the main cardioid;
* `fiber`: if `c` is the only common point of a nest of copies, `M` is locally connected at `c`.

The external project proves them inside `Bd.sizes₁`, together with the estimates of the size of the copies. They are separated here, by the same steps, so that the proof of
"the necklace statement implies MLC" and the criterion for the necklace statement do not contain these estimates.
-/

namespace MLC.Necklace

open MLC.Bd

/-- The tuning data of the external proof: the prime little copies of `M` and their tuning maps (Douady and Hubbard). -/
noncomputable abbrev T : TuningData := Free.Tn.TT Free.Tn.dht

/-- **The renormalizations of `f_c` are the little copies that contain `c`.** -/
theorem litRen : Lit.LitRen T := by
  have G := Free.Tn.good_of Free.Tn.dht Free.TnI.tuneRay
  have E : BaseFacts := Fbr.base
  have hRM := E.riemann
  have hRL := RayL.raysLand E.flower
  have hN := Free.MilS.mil00bL Qch.charts Free.MilS.mil00bS
  have N := hN.full E Btt.extMap MilS.itf.mil_orbit
  have P₁ := RootP.mil00bU.full RayL.janiszewski Btt.rays Btt.boe Btt.hRY hRL Btt.extMap Btt.dh
  have P₂ := P₁.full hRM RayL.janiszewski Btt.rays Btt.boe Btt.hRY hRL
  have P₃ := P₂.full E.flower RayL.janiszewski Btt.rays Btt.boe Btt.hRY hRL
  have P₄ := (P₃.full RayL.janiszewski Btt.rays Btt.boe Btt.hRY hRL).full E.flower Btt.rays Btt.boe Btt.hRY hRL
  have C := McL.mcM94P McL.almost
  have W := words₁ E.unif E.flower E.charts hN.boundary Btt.rays (Free.Bd.copyLit Free.Tn.dht) Gehr.hybHol G.sat (Free.Tn.Sys.allCenters (Free.Tn.sys Free.Tn.dht) Free.Tn.dht)
  exact litRen_of RectF.uniformization E.schoenflies E.flower Btt.rays Btt.boe Btt.hRY hRL hN P₄ C Str.strExists
    (Free.LitRen.portCopies_of' ⟨hRM, Btt.rays, Btt.boe, Btt.hRY, hRL, hN, P₄, C⟩ W Btt.extMap (fun _ hq => ParamFacts.first N hq) G.copies)

/-- The levels of a nest are renormalizations of the parameters in it. -/
theorem level_mem (c : M) (l : ℕ → T.P) (hl : T.Itin c l) (n : ℕ) (hn : 1 ≤ n) : T.lvlPeriod l n ∈ renPeriods c :=
  have G := Free.Tn.good_of Free.Tn.dht Free.TnI.tuneRay
  have A := Free.Bd.copyLit Free.Tn.dht
  Lit.level_mem (NoSize.quarter A.small A.card G.sat (RootMap.oneCycle Flw.flower)) (level₁ A G.sat) c l hl n hn

/-- **The main components of the copies**: images of the disc under univalent maps; no copy meets the main cardioid. -/
theorem tuning : TuningFacts T := by
  have G := Free.Tn.good_of Free.Tn.dht Free.TnI.tuneRay
  have E : BaseFacts := Fbr.base
  have A := Free.Bd.copyLit Free.Tn.dht
  exact (base₁ A (Lit.renormAnyP litRen Str.strUnique McL.mcM71 A.tuning) G.sat (RootMap.oneCycle E.flower) Gehr.hybHol E.charts E.riemann Btt.rays Btt.boe Btt.hRY
    (RayL.raysLand E.flower)).2.1

/-- There are finitely many prime copies of each period. -/
theorem finite_period (n : ℕ) : {i : T.P | T.period i = n}.Finite := by
  have G := Free.Tn.good_of Free.Tn.dht Free.TnI.tuneRay
  have E : BaseFacts := Fbr.base
  have A := Free.Bd.copyLit Free.Tn.dht
  exact fin_of (base₁ A (Lit.renormAnyP litRen Str.strUnique McL.mcM71 A.tuning) G.sat (RootMap.oneCycle E.flower) Gehr.hybHol E.charts E.riemann Btt.rays Btt.boe Btt.hRY
    (RayL.raysLand E.flower)).2.2.1 n

/-- **The fiber criterion**: if `c` is the only common point of a nest of copies, `M` is locally connected at `c`. -/
theorem fiber (c : M) (l : ℕ → T.P) (hl : T.Itin c l) (hu : ∀ c', T.Itin c' l → c' = c) : LCAt c :=
  have G := Free.Tn.good_of Free.Tn.dht Free.TnI.tuneRay
  Fib.lcAt_of_rfiber Btt.extMap Btt.conn_M c.2 (Free.Fbr.itin_fiber (Free.Bd.cx₁ (Free.Tn.Sys.allCenters (Free.Tn.sys Free.Tn.dht) Free.Tn.dht) (Free.Bd.copyLit Free.Tn.dht) G.sat G.copies) c l hl hu)

end MLC.Necklace

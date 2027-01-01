import MLC.Main
import MlcUnconditional.Copies

/-!
# The two size estimates of the external project, apart

In the external project ([KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc), Apache License 2.0, copyright of its authors) the estimate for primitive copies and the estimate for satellite copies at records are proved in one theorem, `MLC.Bd.sizes₁`,
and are used as one package `Out₀`. **The two proofs below are the text of `sizes₁` in `MLC/BdG.lean`**, each one cut to the lines that its conclusion needs. Nothing in them is ours. They are here so that each link of `Links.lean` contains only its own estimate, which
`scripts/proof_size.lean` checks.

* `primitive_only`: the size of the primitive copies [Jaswal, Theorem 1.1 of the preprint on primitive copies];
* `amplification`: the one deep input of the first estimate, a statement on planar pairs; `primitive_of_amplification`: the first estimate from it;
* `record_only`: the size of the satellite copies at weak records [Jaswal, Theorems 1.2, 1.3 of the preprint on satellite nests].
-/

open Set Filter Topology Metric Complex

namespace MLC.Bd.Apart
open MLC.Bd
open MLC.Fib MLC.StarRot MLC.Wr
open scoped Real
open MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Lit
open MLC.Tun (Po Co Tuned)
open MLC.LitRen (SameOrb)
open MLC.Tn (Sys TT RR KK)
open MLC.Ly (Lyu417B TransverseB ChartsAtB NearB)

/-- **Linear amplification** [Jaswal, the preprint on primitive copies, Theorem 3.1], as it is proved in `sizes₁`: a statement on planar pairs, without the Mandelbrot set and without tuning data. -/
theorem amplification : Height.Theorem31 := by
  have E : BaseFacts := Fbr.base
  have hSch := E.schottky
  have G : SurfaceMin := ((((((SurfaceI.mk Sf.arcBound_all).full.full).full E.schoenflies).full E.schoenflies).full).full).full
  have hRays := Btt.rays
  have hBoe := Btt.boe
  have hRY := Btt.hRY
  have hN := MilS.mil00bL Qch.charts MilS.mil00bS
  have N' : ParamFacts.Mil00bOrbit Btt.Phi Btt.Rb := MilS.itf.mil_orbit
  have N := hN.full E Btt.extMap N'
  have hA : RecordWire.PortraitAngles Btt.Yb := portraitAngles (PlaneRest.parabolicFact E.flower) E.sat.unif' E.sat.gaussBonnet N N' hRays hRY
  have B₀ : RayRest Btt.Yb Btt.Phi := ⟨Slod.moving hSch, hBoe, Btt.dh, hA⟩
  exact theorem31_min E G B₀ (juliaRays E.riemann)

/-- `sizes₁` of the external project, for the primitive copies only, with linear amplification as a hypothesis. -/
theorem primitive_only (h31 : Height.Theorem31) {T : TuningData} {rot : T.P → ℝ} {𝒦 : List T.P → M → Set ℂ} (hAll : LitRen.AllCenters T) (hCop : Fib.Copies T Btt.Phi Btt.Rb) (A'' : CopyLit T 𝒦 Btt.Rb) (h417 : Lyu417B) (hTr : CopyFacts T → TransverseB T)
    (hJ : ∀ y : M, 𝒦 [] y = FJ y) (S : ParamFacts.SatTuning T rot Btt.Rb) (D : ParamFacts.AngleTuning T rot Btt.Phi Btt.Rb) (hhalf : ∀ i, T.satellite i → |rot i| ≤ 1 / 2) (hD : DiskChoice T 𝒦)
    (hDou : SibRay.DouadyFact) : (∃ C : ℝ, ∀ w i, ¬ T.satellite i → ∀ ψ, Unif ψ (T.main (w ++ [i])) (T.center (w ++ [i])) → ∀ x ∈ T.copy (w ++ [i]), ‖(x : ℂ) - T.center (w ++ [i])‖ ≤ C * ‖deriv ψ 0‖) := by
  -- the surface and plane facts
  have E : BaseFacts := Fbr.base
  have hPU := E.unif
  have hRM := E.riemann
  have hSch := E.schottky
  have G : SurfaceMin := ((((((SurfaceI.mk Sf.arcBound_all).full.full).full E.schoenflies).full E.schoenflies).full).full).full
  have M71 := McL.mcM71
  have C := McL.mcM94P McL.almost
  have hRQ := RingD.ringQc_of_unif hPU
  have hBR := BersR.motionQc hSch
  have hMo := Slod.motionExt hSch hBR
  have hPJ := ParaJ.paraJordan schoenflies E.flower Btt.boe
  have hRL := RayL.raysLand E.flower
  have hO1 := RootMap.oneCycle E.flower
  have hC := juliaRays hRM
  have hQ := QcCompo.qSmall hRQ hPU (extRiemann hRM)
  have hH := Gauss.hempel hPU
  have hQD := Mori.qcDisk hPU hRM hRQ
  have hQcC := QcCompo.qcComp hRQ hPU (extRiemann hRM) E.schoenflies
  -- rays, portraits, `LitRen`
  have hRays := Btt.rays
  have hBoe := Btt.boe
  have hRY := Btt.hRY
  have hΦ := Btt.extMap
  have hN := MilS.mil00bL Qch.charts MilS.mil00bS
  have N' : ParamFacts.Mil00bOrbit Btt.Phi Btt.Rb := MilS.itf.mil_orbit
  have N := hN.full E hΦ N'
  have P₁ := RootP.mil00bU.full RayL.janiszewski hRays hBoe hRY hRL hΦ Btt.dh
  have P₂ := P₁.full hRM RayL.janiszewski hRays hBoe hRY hRL
  have P₃ := P₂.full E.flower RayL.janiszewski hRays hBoe hRY hRL
  have P₄ := (P₃.full RayL.janiszewski hRays hBoe hRY hRL).full E.flower hRays hBoe hRY hRL
  have W := words₁ hPU E.flower E.charts hN.boundary hRays A'' Gehr.hybHol S hAll
  have hU := Str.strUnique
  have L : LitRen T := litRen_of RectF.uniformization E.schoenflies E.flower hRays hBoe hRY hRL hN P₄ C Str.strExists
    (LitRen.portCopies_of' ⟨hRM, hRays, hBoe, hRY, hRL, hN, P₄, C⟩ W hΦ (fun _ hq => ParamFacts.first N hq) hCop)
  have hLev := level₁ A'' S
  have A₀ := A''
  have H := Gehr.hybHol
  -- `mlc₂₇`, `mlc₂₆`
  obtain ⟨hq, hT, F, hrot, P⟩ := base₁ A'' (renormAnyP L hU M71 A''.tuning) S hO1 H E.charts E.riemann hRays hBoe hRY hRL
  have : T.Quarter := ⟨hq⟩
  have hd := NoSize.card_disj A₀.small A₀.card S
  have hr : Crossing.RotFacts T rot := ⟨hrot, conjFact L hLev hU M71 A₀.tuning S A₀.small F N.limb hhalf hq
    (fun i hi => NoSize.not_attached A₀.card hq hd [] hi) (fun i hi => NoSize.attached A₀.card hd [] hi)⟩
  have hPar := PlaneRest.parabolicFact E.flower
  have hF : PortraitFacts := portraitFacts hPar E.sat.unif' E.sat.gaussBonnet N N' hRays hBoe hRY
  have hA : RecordWire.PortraitAngles Btt.Yb := portraitAngles hPar E.sat.unif' E.sat.gaussBonnet N N' hRays hRY
  have B₀ : RayRest Btt.Yb Btt.Phi := ⟨Slod.moving hSch, hBoe, Btt.dh, hA⟩
  have hLm := level_mem hq hLev
  have hFib : ∀ c l, T.Itin c l → (∀ c', T.Itin c' l → c' = c) → LCAt c := fun c l hl hu =>
    Fib.lcAt_of_rfiber hΦ Btt.conn_M c.2 (Fbr.itin_fiber (cx₁ hAll A'' S hCop) c l hl hu)
  have h3 := period_three hT S D F
  have hRC : HC.RenormCopy T := renormCopy P.small P.touch P.renorm
  have hCe : CenterFacts T Btt.Rb := BasinDisj.centerFacts E.schoenflies (KahnTree.basinJordan E.schoenflies E.riemann E.hyp) (MFacts.modelFacts' E.plane B₀ (hC.vertex E)) F P.small P.tuning P.star
  have B := (E.plane).textbook
  have hM := Btt.conn_M.isPreconnected
  exact primitive_sizes₁ h31 B.qc B.covers B.conf B.riemann B.disk B.collapse B.jordan B.arc M71 hM F (lemniscateRiemann B.riemann) ⟨h417, A''.lyu413, McM.mcm511, hRC, hTr ⟨hRC, hT, F, h3, fin_of F⟩, h3⟩ P.small P.tuning hRays hCe

/-- `sizes₁` of the external project, for the satellite copies only. -/
theorem record_only {T : TuningData} {rot : T.P → ℝ} {𝒦 : List T.P → M → Set ℂ} (hAll : LitRen.AllCenters T) (hCop : Fib.Copies T Btt.Phi Btt.Rb) (A'' : CopyLit T 𝒦 Btt.Rb)
    (hJ : ∀ y : M, 𝒦 [] y = FJ y) (S : ParamFacts.SatTuning T rot Btt.Rb) (D : ParamFacts.AngleTuning T rot Btt.Phi Btt.Rb) (hhalf : ∀ i, T.satellite i → |rot i| ≤ 1 / 2) (hD : DiskChoice T 𝒦)
    (hDou : SibRay.DouadyFact) : (∃ (rot : T.P → ℝ) (θ C : ℝ) (p₀ : ℕ), 0 < θ ∧ θ < 1 ∧ RecordW T rot θ C p₀) := by
  -- the surface and plane facts
  have E : BaseFacts := Fbr.base
  have hPU := E.unif
  have hRM := E.riemann
  have hSch := E.schottky
  have G : SurfaceMin := ((((((SurfaceI.mk Sf.arcBound_all).full.full).full E.schoenflies).full E.schoenflies).full).full).full
  have M71 := McL.mcM71
  have C := McL.mcM94P McL.almost
  have hRQ := RingD.ringQc_of_unif hPU
  have hBR := BersR.motionQc hSch
  have hMo := Slod.motionExt hSch hBR
  have hPJ := ParaJ.paraJordan schoenflies E.flower Btt.boe
  have hRL := RayL.raysLand E.flower
  have hO1 := RootMap.oneCycle E.flower
  have hC := juliaRays hRM
  have hQ := QcCompo.qSmall hRQ hPU (extRiemann hRM)
  have hH := Gauss.hempel hPU
  have hQD := Mori.qcDisk hPU hRM hRQ
  have hQcC := QcCompo.qcComp hRQ hPU (extRiemann hRM) E.schoenflies
  -- rays, portraits, `LitRen`
  have hRays := Btt.rays
  have hBoe := Btt.boe
  have hRY := Btt.hRY
  have hΦ := Btt.extMap
  have hN := MilS.mil00bL Qch.charts MilS.mil00bS
  have N' : ParamFacts.Mil00bOrbit Btt.Phi Btt.Rb := MilS.itf.mil_orbit
  have N := hN.full E hΦ N'
  have P₁ := RootP.mil00bU.full RayL.janiszewski hRays hBoe hRY hRL hΦ Btt.dh
  have P₂ := P₁.full hRM RayL.janiszewski hRays hBoe hRY hRL
  have P₃ := P₂.full E.flower RayL.janiszewski hRays hBoe hRY hRL
  have P₄ := (P₃.full RayL.janiszewski hRays hBoe hRY hRL).full E.flower hRays hBoe hRY hRL
  have W := words₁ hPU E.flower E.charts hN.boundary hRays A'' Gehr.hybHol S hAll
  have hU := Str.strUnique
  have L : LitRen T := litRen_of RectF.uniformization E.schoenflies E.flower hRays hBoe hRY hRL hN P₄ C Str.strExists
    (LitRen.portCopies_of' ⟨hRM, hRays, hBoe, hRY, hRL, hN, P₄, C⟩ W hΦ (fun _ hq => ParamFacts.first N hq) hCop)
  have hLev := level₁ A'' S
  have A₀ := A''
  have H := Gehr.hybHol
  -- `mlc₂₇`, `mlc₂₆`
  obtain ⟨hq, hT, F, hrot, P⟩ := base₁ A'' (renormAnyP L hU M71 A''.tuning) S hO1 H E.charts E.riemann hRays hBoe hRY hRL
  have : T.Quarter := ⟨hq⟩
  have hd := NoSize.card_disj A₀.small A₀.card S
  have hr : Crossing.RotFacts T rot := ⟨hrot, conjFact L hLev hU M71 A₀.tuning S A₀.small F N.limb hhalf hq
    (fun i hi => NoSize.not_attached A₀.card hq hd [] hi) (fun i hi => NoSize.attached A₀.card hd [] hi)⟩
  have hPar := PlaneRest.parabolicFact E.flower
  have hF : PortraitFacts := portraitFacts hPar E.sat.unif' E.sat.gaussBonnet N N' hRays hBoe hRY
  have hA : RecordWire.PortraitAngles Btt.Yb := portraitAngles hPar E.sat.unif' E.sat.gaussBonnet N N' hRays hRY
  have B₀ : RayRest Btt.Yb Btt.Phi := ⟨Slod.moving hSch, hBoe, Btt.dh, hA⟩
  have hLm := level_mem hq hLev
  have hFib : ∀ c l, T.Itin c l → (∀ c', T.Itin c' l → c' = c) → LCAt c := fun c l hl hu =>
    Fib.lcAt_of_rfiber hΦ Btt.conn_M c.2 (Fbr.itin_fiber (cx₁ hAll A'' S hCop) c l hl hu)
  have h3 := period_three hT S D F
  have hRC : HC.RenormCopy T := renormCopy P.small P.touch P.renorm
  have hCe : CenterFacts T Btt.Rb := BasinDisj.centerFacts E.schoenflies (KahnTree.basinJordan E.schoenflies E.riemann E.hyp) (MFacts.modelFacts' E.plane B₀ (hC.vertex E)) F P.small P.tuning P.star
  -- `mlc₂₁`, …, `mlc₁₅`
  have hPl := E.plane
  have B' := E.sat
  have hY := ParamFacts.ext_of_boe hBoe
  have hco := CoverFacts.centerCoord hPl.riemann hPl.cara hPl.hyp
  have hB := CoverFacts.basinFact hPl.riemann
  have B := hPl.textbook
  have hRT := B₀.full hPl
  have hCF : ArmWire.CenterFacts := ((hC.vertex E).full hPl).full B' hB hPar hRT.jordan hco.basins (ParamFacts.motion_of_boe hBoe)
  have hcc := ParamFacts.hasCharts hY hMo hQD (ChartsBase.hasCharts₀ hPl.riemann hPl.cara hPl.hyp)
  obtain ⟨r₁, hr₁, hRE⟩ := exists_rootExt B.riemann B'
  have hRF : ∀ κ ∈ Ioo (0 : ℝ) (1 / 2), ∀ C₁ : ℝ, 1 ≤ C₁ → Centers.RootFacts κ C₁ := fun _ hκ _ _ => RootMap.rootFacts E.flower hPJ hO1 hRL hκ.1
  have h107 := fun κ (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) => ArmTen.prop_107' hCF hY hQ hMo hQD hH hcc hco hRL B'.leauFatou B'.charts hF hr₁ hRE hκ (hRF κ hκ)
  have hSL := ParamFacts.satLink B' H hRays S F
  have hWC := ParamFacts.wakeCycle N N' hΦ B' H hRays hRY S F
  have hl := ContainB.transported_hl hCF B'.leauFatou B'.charts hF hr₁ hRE hRQ E.schoenflies (extRiemann B.riemann) h107
    (fun _ hκ _ h1 h2 => Transport.motion123 hCF (transport_slodkowski hRT.slodkowski) hMo hQcC (PlaneRest.movingUniformization hPU) (MotionFacts.motionQI hMo hRQ hPl.unif hPl.riemann)
      (MotionFacts.motionModulus hMo hRQ) Displace.displacement hBoe hκ h1 h2) hSL P.small hD
  -- `mlc₁₄`, …, `mlc₈`
  obtain ⟨a, b, Wd⟩ := ParamFacts.exists_words N B' H hRays S F
  have hPa := ParamFacts.param N hΦ H hRays S D F Wd
  have hE := extRiemann B.riemann
  have h2 : ∀ θ : ℝ, 0 < θ → θ < 1 → Crossing.RecordInputsW T rot θ Btt.Phi := fun θ h1 h2 =>
    RecordWire.recordInputsW B'.unif B'.unif' B'.gaussBonnet B'.schottky B'.leauFatou B'.charts hRT.slodkowski hB hPar hRT.jordan hF hr₁ hRE hSL F Btt.conn_M.isPreconnected hΦ hBoe hRT.dh hRT.portrait hPa
      (fun κ hκ _ h1 h2 => ArmWire.prop113b hCF hBoe hκ h1 h2 (h107 κ hκ)) h1
      fun κ hκ => Sib21.prop215_actualW hCF hRT hΦ B'.leauFatou B'.charts hF hr₁ hRE hPl.riemann hDou N N' hRays hRY H S F hSL E.flower (TwoRiemann.riemann hPl.riemann) hRF hY h107 Wd hPa h1 h2 hκ
  -- `mlc₇`, …, `mlc₄`
  obtain ⟨κ, hκ, εF, hε, hεκ, HX⟩ := SatFam.exists_satComps B'.unif B'.unif' B'.gaussBonnet B'.schottky B'.leauFatou B'.charts hF hr₁ hRE
  obtain ⟨ψ, -, hW, hR⟩ := HX hSL
  obtain ⟨μ, U, hμ⟩ := exists_copyMult hPa.copyWake hκ hW (fun w i hw hi => (hR w i hw hi).1) (fun w i hw hi => (hR w i hw hi).2)
  have J : SmallReturns T rot 𝒦 μ := smallReturns B'.unif' E.schoenflies hCF.index hE Btt.conn_M.isPreconnected P.small hD (fun c hc => ArmWire.boe_boettcher hBoe (FinOrb.Gr_eq_zero hc)) hWC hSL hμ
  have J' : SmallJulias T rot μ (ell T 𝒦) := ⟨J.self, J.parent, ell_nil hE P.small hJ⟩
  obtain ⟨Cs, hCs, hL⟩ : ∃ Cs, 1 ≤ Cs ∧ LoopLengths T ψ (ell T 𝒦) Cs := by
    obtain ⟨C₂₁, c₈, εF, C, C₁₁, h1, h2, h3, h4, h5⟩ := hl κ hκ
    exact loopLengths h1 h2 h3 h4 (h5 ψ hW)
  have Sc := hμ.satCharts F hW (fun w i hw hi => (hR w i hw hi).1) Btt.conn_M.isPreconnected
  have hJu := juliaInputsW hκ hε hεκ B'.schottky hB hPar hSL hhalf Sc (fun w i hw hi => (hR w i hw hi).2) J' hL
  have hM := Btt.conn_M.isPreconnected
  -- [Jas26b, Theorems 1.2, 1.3]
  obtain ⟨C₀, p₀, hrec⟩ := sizeW hM (firstStep_of_chartsW hκ Sc (exponentBoundW hCs hJu)) (Crossing.secondStep_of_inputsW hM (theta_pos hCs) hr hΦ (h2 _ (theta_pos hCs) (theta_lt hCs)))
  exact ⟨rot, _, C₀, p₀, theta_pos hCs, theta_lt hCs, hrec⟩

/-- The estimate for the primitive copies of our tuning data, from linear amplification. -/
theorem primitive_of_amplification (h31 : Height.Theorem31) : ∃ C : ℝ, ∀ w i, ¬ Necklace.T.satellite i → ∀ ψ, Unif ψ (Necklace.T.main (w ++ [i])) (Necklace.T.center (w ++ [i])) → ∀ x ∈ Necklace.T.copy (w ++ [i]), ‖(x : ℂ) - Necklace.T.center (w ++ [i])‖ ≤ C * ‖deriv ψ 0‖ :=
  have G := Tn.good_of Tn.dht TnI.tuneRay
  primitive_only h31 ((Tn.sys Tn.dht).allCenters Tn.dht) G.copies (copyLit Tn.dht) (Ly.lyu417B_graphs (Lg.graphs Ly.mating Ly.uniqLine))
    (fun F => Ly.transverseB (Lg.graphs Ly.mating Ly.uniqLine) F.renorm F.fin F.period) G.nil G.sat G.ang G.half G.disks TnI.douadyFact

/-- The estimate for the primitive copies of our tuning data. -/
theorem primitive : ∃ C : ℝ, ∀ w i, ¬ Necklace.T.satellite i → ∀ ψ, Unif ψ (Necklace.T.main (w ++ [i])) (Necklace.T.center (w ++ [i])) → ∀ x ∈ Necklace.T.copy (w ++ [i]), ‖(x : ℂ) - Necklace.T.center (w ++ [i])‖ ≤ C * ‖deriv ψ 0‖ :=
  primitive_of_amplification amplification

/-- The estimate for the satellite copies of our tuning data, from its two steps [Jaswal, the preprint on satellite nests]: the first one for a small earlier period or a rotation number that is not small, the second one for the other levels. -/
theorem record_of_steps {rot : Necklace.T.P → ℝ} {θ : ℝ} (S1 : FirstStepW Necklace.T rot θ) (S2 : Crossing.SecondStepW Necklace.T rot θ) : ∃ (C : ℝ) (p₀ : ℕ), RecordW Necklace.T rot θ C p₀ :=
  sizeW Btt.conn_M.isPreconnected S1 S2

/-- The estimate for the satellite copies of our tuning data. -/
theorem record : ∃ (rot : Necklace.T.P → ℝ) (θ C : ℝ) (p₀ : ℕ), 0 < θ ∧ θ < 1 ∧ RecordW Necklace.T rot θ C p₀ :=
  have G := Tn.good_of Tn.dht TnI.tuneRay
  record_only ((Tn.sys Tn.dht).allCenters Tn.dht) G.copies (copyLit Tn.dht) G.nil G.sat G.ang G.half G.disks TnI.douadyFact

end MLC.Bd.Apart

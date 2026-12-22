import Mlc.Foundations.FWindProps
import Mlc.Foundations.FRiemLog

/-!
# Logarithms from path independence

A nonvanishing continuous function `f` on a path connected, locally path connected space `A` has a
continuous logarithm as soon as the change of logarithm of `f ∘ γ` along a path `γ` from a base
point depends only on the endpoint of `γ`
(`exists_continuous_log_of_pathIndependent`). This is the lifting criterion of covering space
theory for the covering `exp : ℂ → ℂ ∖ {0}`, with the monodromy replaced by the change of
logarithm of `FWindBasic`.

`exists_continuous_log_of_loops` rephrases the hypothesis for an open connected `U ⊆ ℂ`: it is
enough that every loop in `U` is mapped by `h` to a loop of change of logarithm `0` (winding
number `0` around `0`).
-/

open Complex Set Topology
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- **Lifting criterion for `exp`.** If the change of logarithm of `f ∘ γ` only depends on the
endpoint of the path `γ` starting at `a₀`, then `f` has a continuous logarithm. -/
theorem exists_continuous_log_of_pathIndependent {A : Type*} [TopologicalSpace A]
    [PathConnectedSpace A] [LocallyPathConnectedSpace A] (f : C(A, ℂ)) (hf : ∀ a, f a ≠ 0) (a₀ : A)
    (hind : ∀ γ γ' : C(𝕀, A), γ 0 = a₀ → γ' 0 = a₀ → γ 1 = γ' 1 →
      logChange (f.comp γ) 0 = logChange (f.comp γ') 0) :
    ∃ F : C(A, ℂ), ∀ a, exp (F a) = f a := by
  let f' : C(A, {z : ℂ // z ≠ 0}) := ⟨fun a => ⟨f a, hf a⟩, by fun_prop⟩
  have he : expPunctured (log (f a₀)) = f' a₀ :=
    Subtype.ext (Complex.exp_log (hf a₀))
  have hlog : ∀ (γ : C(𝕀, A)) (Γ : C(𝕀, ℂ)), expPunctured ∘ Γ = f'.comp γ →
      logChange (f.comp γ) 0 = Γ 1 - Γ 0 := by
    intro γ Γ hΓ
    refine logChange_eq_of_lift (f.comp γ) 0 Γ.continuous (fun t => ?_)
    have := congrFun hΓ t
    simpa [expPunctured, f'] using congrArg Subtype.val this
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.isLocalHomeomorph.existsUnique_continuousMap_lifts
    f' a₀ (log (f a₀)) he
    (fun γ hγ => by
      obtain ⟨Γ, hΓ, hΓ0⟩ := isCoveringMap_exp.exists_path_lifts (f'.comp γ) (log (f a₀))
        (by rw [ContinuousMap.comp_apply, hγ]; exact he.symm)
      exact ⟨Γ, hΓ0, hΓ⟩)
    (fun γ γ' Γ Γ' hγ hγ' hΓ hΓ' hl hl' h1 => by
      have e1 := hlog γ Γ hl
      have e2 := hlog γ' Γ' hl'
      have := hind γ γ' hγ hγ' h1
      rw [e1, e2, hΓ, hΓ'] at this
      linear_combination this)
  refine ⟨⟨fun a => (F a), ?_⟩, fun a => ?_⟩
  · exact F.continuous
  · have := congrFun hF a
    simpa [expPunctured, f'] using congrArg Subtype.val this

/-- **Logarithms on open connected sets from winding numbers.** Let `U ⊆ ℂ` be open and connected,
`h` continuous and zero-free on `U`. If `h ∘ κ` has winding number `0` around `0` for every loop `κ`
in `U`, then `h` has a continuous logarithm on `U`. -/
theorem exists_log_of_loops {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) {h : ℂ → ℂ}
    (hh : ContinuousOn h U) (hh0 : ∀ z ∈ U, h z ≠ 0)
    (hloop : ∀ κ q : C(𝕀, ℂ), (∀ t, κ t ∈ U) → κ 0 = κ 1 → (∀ t, q t = h (κ t)) →
      windingNumber q 0 = 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L U ∧ ∀ z ∈ U, exp (L z) = h z := by
  have : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.mp ((hU.isConnected_iff_isPathConnected).mp hUc)
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨a₀⟩ : Nonempty U := hUc.nonempty.to_subtype
  let f : C(U, ℂ) := ⟨fun a => h a, hh.domRestrict⟩
  have hf : ∀ a, f a ≠ 0 := fun a => hh0 a a.2
  have hind : ∀ γ γ' : C(𝕀, U), γ 0 = a₀ → γ' 0 = a₀ → γ 1 = γ' 1 →
      logChange (f.comp γ) 0 = logChange (f.comp γ') 0 := by
    intro γ γ' hγ hγ' h1
    let P : Path (f a₀) (f (γ 1)) := ⟨f.comp γ, by simp [hγ], rfl⟩
    let P' : Path (f a₀) (f (γ 1)) := ⟨f.comp γ', by simp [hγ'], by simp [h1]⟩
    let Pγ : Path (a₀ : ℂ) ((γ 1 : U) : ℂ) :=
      ⟨⟨fun t => (γ t : ℂ), by fun_prop⟩, by simp [hγ], rfl⟩
    let Pγ' : Path (a₀ : ℂ) ((γ 1 : U) : ℂ) :=
      ⟨⟨fun t => (γ' t : ℂ), by fun_prop⟩, by simp [hγ'], by simp [h1]⟩
    have hP : ∀ t, P t ≠ 0 := fun t => hf _
    have hP' : ∀ t, P' t ≠ 0 := fun t => hf _
    have hQ : ∀ t, (P.trans P'.symm) t ≠ 0 := by
      intro t
      simp only [Path.trans_apply]
      split_ifs
      · exact hP _
      · exact hP' _
    have hκ : ∀ t, (Pγ.trans Pγ'.symm) t ∈ U := by
      intro t
      simp only [Path.trans_apply]
      split_ifs
      · exact (γ _).2
      · exact (γ' _).2
    have hq : ∀ t, (P.trans P'.symm) t = h ((Pγ.trans Pγ'.symm) t) := by
      intro t
      simp only [Path.trans_apply]
      split_ifs <;> rfl
    have hw : windingNumber (P.trans P'.symm).toContinuousMap 0 = 0 :=
      hloop (Pγ.trans Pγ'.symm).toContinuousMap (P.trans P'.symm).toContinuousMap hκ
        (by simp) hq
    have hl := logChange_eq_windingNumber (P.trans P'.symm).toContinuousMap hQ (by simp)
    rw [hw, logChange_trans P P'.symm hP (fun t => hP' _), logChange_symm P' hP'] at hl
    have : logChange P.toContinuousMap 0 = logChange P'.toContinuousMap 0 := by
      linear_combination hl
    exact this
  obtain ⟨F, hF⟩ := exists_continuous_log_of_pathIndependent f hf a₀ hind
  classical
  refine ⟨fun z => if hz : z ∈ U then F ⟨z, hz⟩ else 0, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext z
    simp [z.2]
  · show cexp (if hz : z ∈ U then F ⟨z, hz⟩ else 0) = h z
    rw [dite_eq_left hz]; exact hF ⟨z, hz⟩

/-- **Holomorphic logarithms from winding numbers.** If moreover `h` is holomorphic on `U`, the
logarithm is holomorphic. -/
theorem exists_holomorphic_log_of_loops {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) (hh0 : ∀ z ∈ U, h z ≠ 0)
    (hloop : ∀ κ q : C(𝕀, ℂ), (∀ t, κ t ∈ U) → κ 0 = κ 1 → (∀ t, q t = h (κ t)) →
      windingNumber q 0 = 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ ∀ z ∈ U, exp (L z) = h z := by
  obtain ⟨L, hLc, hL⟩ := exists_log_of_loops hU hUc hh.continuousOn hh0 hloop
  refine ⟨L, fun z hz => ?_, hL⟩
  refine (MLC.Foundations.Riem.differentiableAt_of_exp_eq (hh.differentiableAt (hU.mem_nhds hz))
    (hh0 z hz) (hLc.continuousAt (hU.mem_nhds hz)) ?_).differentiableWithinAt
  filter_upwards [hU.mem_nhds hz] with w hw using hL w hw

end MLC.Foundations.Wind

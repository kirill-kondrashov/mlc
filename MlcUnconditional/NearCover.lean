import MlcUnconditional.NearBase
import MlcUnconditional.ScaleCover

/-!
# The conjugacy for a near parameter in the logarithmic coordinate

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on markings near a parameter. No code of Kurik, no result of Jaswal.

* `NearBase.off`: the map near the identity takes the points above the level `b / 2` off the small Julia set.
* **`exists_near_cover`**: a homeomorphism `Φ` of the plane that commutes with the doubling and covers the map near the identity on a fundamental ring, in the logarithmic coordinates of the two straightenings.
-/

open Set Filter Topology Complex NoWanderingDomains
open scoped Real

namespace MLC.Qc

open MLC.Quadratic MLC.Research

noncomputable section

variable {y₀ y η η₁ : ℂ} {p : ℕ} {F : LevelFrame y₀ p} {G : LevelFrame y p} {χ χi χ₁ χ₁i Θ : ℂ → ℂ} {t a b s e : ℝ} {V₁ : Set ℂ}

/-- **Points above the level `b / 2`** go to points of the disc off the small Julia set. -/
lemma NearBase.off (N : NearBase F η χ a b s e y G Θ) (X : Tube F η χ χi {w | green_function η w < t}) (X₁ : Tube G η₁ χ₁ χ₁i V₁) (hK₁ : K η₁ ⊆ V₁) (hb : 0 < b) (hba : b < a) (hab : a < 2 * b) (hat : a < t) {z : ℂ} (hz : z ∈ F.D 0) (h1 : b / 2 ≤ green_function η (χ z)) (h2 : green_function η (χ z) < a) : Θ z ∈ G.D 0 ∧ χ₁ (Θ z) ∉ K η₁ := by
  -- points of the small Julia set are deep
  have deep : ∀ u ∈ G.D 0, χ₁ u ∈ K η₁ → green_function η (χ u) < b / 2 := fun u hu hK => by
    have h3 : u ∈ G.E := X₁.mem_E u hu (hK₁ (fc_mem_K_iff.2 hK))
    have h4 : (fc y)^[p] u ∈ G.E := X₁.mem_E _ (G.return_E h3) (hK₁ (by rw [X₁.conj u h3]; exact fc_mem_K_iff.2 (fc_mem_K_iff.2 hK)))
    exact (N.deep u h3 h4).2
  by_cases h3 : b ≤ green_function η (χ z)
  · have h4 := N.id_near z hz h2 h3
    rw [h4]
    have h5 : z ∈ G.D 0 := by rw [N.D_zero]; exact ⟨hz, h2⟩
    exact ⟨h5, fun h => by linarith [deep z h5 h]⟩
  by_cases h4 : a / 2 ≤ green_function η (χ z)
  · obtain ⟨g1, g2, g3⟩ := N.gap z hz h4 (not_le.1 h3).le
    have h5 : Θ z ∈ G.D 0 := by rw [N.D_zero]; exact ⟨g1, g3⟩
    exact ⟨h5, fun h => by linarith [deep _ h5 h]⟩
  · have h4' := not_le.1 h4
    have hE : z ∈ F.E := X.mem_E z hz (by show green_function η _ < t; rw [green_function_functional_eq]; linarith)
    obtain ⟨g1, g2⟩ := N.conj z hE (by linarith) (by linarith)
    refine ⟨G.E_sub g1, fun h => ?_⟩
    have h5 : χ₁ ((fc y)^[p] (Θ z)) ∈ K η₁ := by rw [X₁.conj _ g1]; exact fc_mem_K_iff.2 h
    have h6 := deep _ (G.return_E g1) h5
    rw [g2, X.conj z hE, green_function_functional_eq] at h6
    linarith

/-- **The conjugacy in the logarithmic coordinate.** `H`, `H₁` are quasiconformal maps of the plane that agree with the straightenings on the discs. -/
theorem exists_near_cover_qc (N : NearBase F η χ a b s e y G Θ) (X : Tube F η χ χi {w | green_function η w < t}) (X₁ : Tube G η₁ χ₁ χ₁i V₁) (hK₁ : K η₁ ⊆ V₁) (hb : 0 < b) (hab : a < 2 * b) (hat : a < t) {c : ℝ} (hbc : b < c) (hca : c < a)
    {H H₁ : ℂ → ℂ} {Q Q₁ : ℝ} (hH : IsQCGeometric H Q) (hH₁ : IsQCGeometric H₁ Q₁) (eH : ∀ z ∈ F.D 0, χ z = H z) (eH₁ : ∀ z ∈ G.D 0, χ₁ z = H₁ z) :
    ∃ Φ : ℂ → ℂ, PlaneCover Φ ∧ (∃ Q, IsQCGeometric Φ Q) ∧ (∀ v : ℂ, 0 ≤ v.im → 2 * v.im ≤ c → Φ (2 * v) = 2 * Φ v) ∧ ∀ v : ℂ, b / 2 ≤ v.im → v.im ≤ c → pt η₁ (Φ v) = χ₁ (Θ (χi (pt η v))) := by
  have hη := X.mem
  have hη₁ := X₁.mem
  have hba : b < a := hbc.trans hca
  have hb2 : 0 < b / 2 := by positivity
  have hp := F.two_le
  -- the map of the plane between the two coordinates
  have hh := hH.2.1.isHomeomorph
  set Hi : ℂ → ℂ := ⇑(hh.homeomorph H).symm with hHi
  have e1 : ∀ z, Hi (H z) = z := fun z => (hh.homeomorph H).symm_apply_apply z
  have hHiχ : ∀ w, green_function η w < t → Hi w = χi w ∧ χi w ∈ F.D 0 ∧ χ (χi w) = w := fun w hw => by
    have g1 := X.imaps (show w ∈ {w | green_function η w < t} from hw)
    have g2 := X.right w hw
    refine ⟨?_, g1, g2⟩
    conv_lhs => rw [← g2, eH _ g1]
    exact e1 _
  set Ψ : ℂ → ℂ := (H₁ ∘ Θ) ∘ Hi with hΨ
  have qΘ : IsQCGeometric Θ ((1 + 1 / 3) / (1 - 1 / 3)) := by
    obtain ⟨β, g1, g2⟩ := normInf_of_diffeo N.diffeo (by norm_num)
    exact geometric_of_normInf (by norm_num) (by norm_num) g1 g2
  have qΨ := (hH₁.comp qΘ).comp (isQCGeometric_inv_of_isQCGeometric hH)
  -- on the ring
  have ring : ∀ w, b / 2 ≤ green_function η w → green_function η w < a → Ψ w = χ₁ (Θ (χi w)) ∧ Ψ w ∈ V₁ ∧ Ψ w ∉ K η₁ := fun w h1 h2 => by
    obtain ⟨g1, g2, g3⟩ := hHiχ w (h2.trans hat)
    obtain ⟨g4, g5⟩ := N.off X X₁ hK₁ hb hba hab hat g2 (by rw [g3]; exact h1) (by rw [g3]; exact h2)
    have g6 : Ψ w = χ₁ (Θ (χi w)) := by
      show H₁ (Θ (Hi w)) = _
      rw [g1, eH₁ _ g4]
    rw [g6]; exact ⟨rfl, X₁.maps g4, g5⟩
  have conj : ∀ w, b / 2 ≤ green_function η w → 2 * green_function η w < a → Ψ (fc η w) = fc η₁ (Ψ w) := fun w h1 h2 => by
    have g0 : green_function η (fc η w) = 2 * green_function η w := green_function_functional_eq _ _
    obtain ⟨g1, g2, g3⟩ := hHiχ w (by linarith)
    obtain ⟨g1', g2', g3'⟩ := hHiχ (fc η w) (by linarith)
    have hE : χi w ∈ F.E := X.mem_E _ g2 (by rw [g3]; show green_function η _ < t; linarith)
    have g4 : (fc y₀)^[p] (χi w) = χi (fc η w) := by rw [← X.left _ (F.return_E hE), X.conj _ hE, g3]
    obtain ⟨g5, g6⟩ := N.conj _ hE (by rw [g3]; linarith) (by rw [g3]; exact h2)
    rw [(ring w h1 (by linarith)).1, (ring (fc η w) (by linarith) (by linarith)).1, ← X₁.conj _ g5, g6, g4]
    congr 1
    exact N.id_near _ g2' (by rw [g3']; linarith) (by rw [g3']; linarith)
  have hval : Ψ η = η₁ := by
    have g0 : green_function η η = 0 := green_self hη
    obtain ⟨g1, g2, g3⟩ := hHiχ η (by rw [g0]; linarith)
    have g4 : χi η = (fc y₀)^[p - 1] y₀ := by rw [← X.val, X.left _ (F.iter_map (by omega) F.val_mem)]
    show H₁ (Θ (Hi η)) = η₁
    rw [g1, g4, N.val, ← eH₁ _ (G.iter_map (by omega) G.val_mem), X₁.val]
  -- the caps
  obtain ⟨τ, hτ, hτΨ⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ w, b / 2 ≤ green_function η w → green_function η w ≤ c → τ ≤ green_function η₁ (Ψ w) := by
    have hC : IsCompact {z | b / 2 ≤ green_function η z ∧ green_function η z ≤ c} := Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const (continuous_green_function η)).inter (isClosed_le (continuous_green_function η) continuous_const)) ((MLC.Waves.isBounded_sublevel (c := η) (c + 1)).subset fun z hz => by
      have h2 : green_function η z ≤ c := hz.2
      show green_function η z < c + 1; linarith)
    have hi : ((b : ℂ) * I).im = b := by simp
    have hne : pt η (b * I) ∈ {z | b / 2 ≤ green_function η z ∧ green_function η z ≤ c} := by
      have h2 : green_function η (pt η (b * I)) = b := by rw [green_pt hη (by rw [hi]; exact hb), hi]
      exact ⟨by rw [h2]; linarith, by rw [h2]; exact hbc.le⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hC.exists_isMinOn ⟨_, hne⟩ ((continuous_green_function η₁).comp qΨ.2.1.isHomeomorph.continuous).continuousOn
    exact ⟨green_function η₁ (Ψ z₀), (green_function_pos_iff_not_mem_K η₁ _).2 (ring z₀ hz₀.1 (hz₀.2.trans_lt hca)).2.2, fun z h1 h2 => hmin ⟨h1, h2⟩⟩
  obtain ⟨κ, κ0, -, hcap⟩ := exists_caps hb2
  obtain ⟨κ₁, κ0₁, -, hcap₁⟩ := exists_caps hτ
  obtain ⟨ca, c1, c2, c3⟩ := hcap η hη 0 zero_mem_M
  obtain ⟨cb, d1, d2, d3⟩ := hcap₁ η₁ hη₁ 0 zero_mem_M
  have cq : ∀ {f : ℂ → ℂ} {κ : ℝ}, 0 ≤ κ → IsDiffeo f κ → IsQCGeometric f ((1 + κ) / (1 - κ)) := fun {f κ} h0 hf => by
    obtain ⟨β, h1, h2⟩ := normInf_of_diffeo hf h0
    exact geometric_of_normInf h0 hf.lt_one h1 h2
  set ci : ℂ → ℂ := ⇑(c1.homeo.homeomorph ca).symm with hci
  have e2 : ∀ z, ci (ca z) = z := fun z => (c1.homeo.homeomorph ca).symm_apply_apply z
  obtain ⟨Q₀, gh⟩ : ∃ Q₀, IsQCGeometric ((cb ∘ Ψ) ∘ ci) Q₀ := ⟨_, ((cq κ0₁ d1).comp qΨ).comp (isQCGeometric_inv_of_isQCGeometric (cq κ0 c1))⟩
  set h₀ : ℂ → ℂ := (cb ∘ Ψ) ∘ ci with hh₀
  have h00 : h₀ 0 = 0 := by
    show cb (Ψ (ci 0)) = 0
    have g1 : ci 0 = η := (congrArg ci c3.symm).trans (e2 η)
    rw [g1, hval, d3]
  have hge : ∀ v : ℂ, b / 2 ≤ v.im → 0 < v.im := fun v h => by linarith
  have h₀v : ∀ v : ℂ, b / 2 ≤ v.im → v.im ≤ c → h₀ (ex v) = phiU (η₁, Ψ (pt η v)) ∧ 1 < ‖h₀ (ex v)‖ := fun v h1 h2 => by
    have hv := hge v h1
    have g0 : green_function η (pt η v) = v.im := green_pt hη hv
    have g1 : 1 < ‖ex v‖ := by rw [norm_ex]; exact Real.one_lt_exp_iff.2 hv
    have g2 : ca (pt η v) = ex v := by rw [c2 _ (by rw [g0]; exact h1), bconj_pt hη hv]; exact psiU_zero g1
    have g3 := (ring (pt η v) (by rw [g0]; exact h1) (by rw [g0]; linarith)).2.2
    have g4 : 1 < ‖phiU (η₁, Ψ (pt η v))‖ := by have := phiU_mem hη₁ hη₁ g3; rwa [Omc_eq_of_mem hη₁] at this
    have g5 : h₀ (ex v) = phiU (η₁, Ψ (pt η v)) := by
      show cb (Ψ (ci (ex v))) = _
      rw [← g2, e2, d2 _ (hτΨ _ (by rw [g0]; exact h1) (by rw [g0]; exact h2)), bconj]
      exact psiU_zero g4
    exact ⟨g5, by rw [g5]; exact g4⟩
  -- the lift
  have k0 : 1 ≤ Q₀ := gh.1
  obtain ⟨β, β1, β2⟩ := isQCAnalytic_of_isQCGeometric gh.1 gh
  obtain ⟨F₀, _, f1, -, f3, f4⟩ := exists_ex_lift β2 h00 (div_nonneg (by linarith) (by linarith)) (by rw [div_lt_one (by linarith)]; linarith) β1
  have Fc := f1.1.1.continuous
  have hS : IsPreconnected {v : ℂ | b / 2 ≤ v.im ∧ 2 * v.im ≤ c} := by
    have h1 : {v : ℂ | b / 2 ≤ v.im ∧ 2 * v.im ≤ c} = {v : ℂ | b / 2 ≤ v.im} ∩ {v : ℂ | v.im ≤ c / 2} := by
      ext v; simp only [mem_setOf_eq, mem_inter_iff]
      constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by linarith⟩
    rw [h1]; exact ((convex_halfSpace_im_ge (b / 2)).inter (convex_halfSpace_im_le (c / 2))).isPreconnected
  obtain ⟨n, hn⟩ := lifts_differ (F := fun v => F₀ (2 * v)) (G := fun v => 2 * F₀ v) (by fun_prop) (by fun_prop) hS fun v hv => by
    have hv0 := hge v hv.1
    have h2v : b / 2 ≤ (2 * v).im ∧ (2 * v).im ≤ c := by rw [im_two_mul]; exact ⟨by linarith [hv.1], hv.2⟩
    show ex (F₀ (2 * v)) = ex (2 * F₀ v)
    have g0 : green_function η (pt η v) = v.im := green_pt hη hv0
    have g3 := (ring (pt η v) (by rw [g0]; exact hv.1) (by rw [g0]; linarith [hv.2])).2.2
    rw [f3, (h₀v (2 * v) h2v.1 h2v.2).1, ex_two_mul (F₀ v), f3, (h₀v v hv.1 (by linarith [hv.2])).1, ← fc_pt hη hv0, conj _ (by rw [g0]; exact hv.1) (by rw [g0]; linarith [hv.2])]
    exact bottcherU_fc (goodLog_choice η₁).1 (by rw [Uc_eq_compl_K hη₁]; exact g3)
  set ν : ℂ → ℂ := fun v => F₀ v + n * (2 * π) with hν
  have νex : ∀ v, ex (ν v) = h₀ (ex v) := fun v => by simp only [hν]; rw [ex_add_int, f3]
  obtain ⟨Φs, r1, r2, r3, -⟩ := exists_scale_cover hb hbc (by linarith) (ν := ν) (by simp only [hν]; fun_prop) (fun v _ _ => by simp only [hν]; rw [f4]; ring)
    (fun v h1 h2 => by have h3 : F₀ (2 * v) = 2 * F₀ v + n * (2 * π) := hn v ⟨h1, h2⟩; simp only [hν]; rw [h3]; ring)
    (fun v h1 h2 => by have h3 := (h₀v v h1 h2).2; rwa [← νex, norm_ex, Real.one_lt_exp_iff] at h3)
  -- the extension by the identity
  have hex : ∀ ζ : ℂ, 1 < ‖ζ‖ → ∃ v : ℂ, ex v = ζ ∧ 0 < v.im := fun ζ hζ => by
    obtain ⟨v, rfl⟩ : ∃ v, ex v = ζ := ⟨_, ex_surj (norm_pos_iff.1 (one_pos.trans hζ))⟩
    rw [norm_ex, Real.one_lt_exp_iff] at hζ; exact ⟨v, rfl, hζ⟩
  obtain ⟨g, g1, g2, -, g4⟩ := exists_conj_extension (B := push Φs) (h₀ := h₀) (a := b / 2) (b := c) hb2 (by linarith) ((push_cont r1.period r1.cont).mono fun ζ hζ => hζ.1) (fun ζ h1 _ => by
      obtain ⟨v, rfl, hv⟩ := hex ζ h1
      rw [push_ex r1.period, norm_ex]; exact Real.one_lt_exp_iff.2 (r1.pos v hv)) (fun ζ h1 h2 => by
      obtain ⟨v, rfl, hv⟩ := hex ζ h1
      rw [norm_ex, ← Real.exp_nat_mul, Real.exp_le_exp] at h2
      push_cast at h2
      rw [← ex_two_mul, push_ex r1.period, push_ex r1.period, r2 v hv h2, ex_two_mul]) gh h00 (fun ζ h1 h2 => by
      obtain ⟨v, rfl, hv⟩ := hex ζ ((Real.one_lt_exp_iff.2 hb2).trans_le h1)
      rw [norm_ex, Real.exp_le_exp] at h1 h2
      rw [push_ex r1.period, r3 v h1 h2, νex])
  have hc0 : 0 < c := hb.trans hbc
  obtain ⟨Φ, p1, p2, p3, p4, p5⟩ := exists_square_lift (b := c) hc0 g1 (g4 0 (by simp)) fun ζ h1 h2 => by
    obtain ⟨v, rfl, hv⟩ := hex ζ h1
    have h2' := h2
    rw [norm_ex, ← Real.exp_nat_mul, Real.exp_le_exp] at h2'
    push_cast at h2'
    rw [g2 _ h1 (by rw [norm_ex, Real.exp_le_exp]; linarith), ← ex_two_mul, g2 _ (by rw [norm_ex, Real.one_lt_exp_iff, im_two_mul]; positivity) (by rw [norm_ex, Real.exp_le_exp, im_two_mul]; exact h2'),
      push_ex r1.period, push_ex r1.period, r2 v hv h2', ex_two_mul]
  have Φc := p1.2.1.isHomeomorph.continuous
  refine ⟨Φ, ⟨p1.2.1.isHomeomorph, p3, fun v hv => ?_⟩, ⟨_, p1⟩, p4, fun v h1 h2 => ?_⟩
  · obtain ⟨n, hn⟩ := lifts_differ Φc continuous_id (S := {v : ℂ | v.im ≤ 0}) (convex_halfSpace_im_le 0).isPreconnected fun v hv => by
      rw [p2, g4 _ (by rw [norm_ex]; exact Real.exp_le_one_iff.2 hv)]; rfl
    have h3 := hn 0 (by simp)
    rw [p5 0 (by simp)] at h3
    have h4 : (n : ℂ) * (2 * π) = 0 := by simpa using h3.symm
    have h5 := hn v hv
    rw [h4, add_zero] at h5; exact h5
  · have hv := hge v h1
    have g0 : green_function η (pt η v) = v.im := green_pt hη hv
    obtain ⟨q1, -, q3⟩ := ring (pt η v) (by rw [g0]; exact h1) (by rw [g0]; linarith)
    show psiU η₁ (ex (Φ v)) = _
    rw [p2, g2 _ (by rw [norm_ex]; exact Real.one_lt_exp_iff.2 hv) (by rw [norm_ex]; exact Real.exp_le_exp.2 h2), push_ex r1.period, r3 v h1 h2, νex, (h₀v v h1 h2).1, ← q1]
    exact bconj_self hη₁ q3

/-- **The conjugacy in the logarithmic coordinate.** `H`, `H₁` are quasiconformal maps of the plane that agree with the straightenings on the discs. -/
theorem exists_near_cover (N : NearBase F η χ a b s e y G Θ) (X : Tube F η χ χi {w | green_function η w < t}) (X₁ : Tube G η₁ χ₁ χ₁i V₁) (hK₁ : K η₁ ⊆ V₁) (hb : 0 < b) (hab : a < 2 * b) (hat : a < t) {c : ℝ} (hbc : b < c) (hca : c < a)
    {H H₁ : ℂ → ℂ} {Q Q₁ : ℝ} (hH : IsQCGeometric H Q) (hH₁ : IsQCGeometric H₁ Q₁) (eH : ∀ z ∈ F.D 0, χ z = H z) (eH₁ : ∀ z ∈ G.D 0, χ₁ z = H₁ z) :
    ∃ Φ : ℂ → ℂ, PlaneCover Φ ∧ (∀ v : ℂ, 0 ≤ v.im → 2 * v.im ≤ c → Φ (2 * v) = 2 * Φ v) ∧ ∀ v : ℂ, b / 2 ≤ v.im → v.im ≤ c → pt η₁ (Φ v) = χ₁ (Θ (χi (pt η v))) := by
  obtain ⟨Φ,P,_,two,eq⟩ := exists_near_cover_qc N X X₁ hK₁ hb hab hat hbc hca hH hH₁ eH eH₁
  exact ⟨Φ,P,two,eq⟩

end

end MLC.Qc

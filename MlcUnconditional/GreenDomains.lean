import MlcUnconditional.ContinuumRing
import MlcUnconditional.Islands
import MlcUnconditional.StableSystem

/-!
# The discs below a level of the Green function, without a cycle

For stage 7 of `docs/plans/bounded_satellites.md`; the hypotheses of the stable system, `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

`f = z² + c` with `c ∈ M`, `D_t = {G < 2 ^ (-t)}`, and `K i` are at least three disjoint full continua in the filled Julia set, permuted by `f` as a set, whose union contains the critical value: the bushes of a level.

* **`holedDomain_green`**: a disc `{G < s}` without finitely many disjoint full continua is a `HoledDomain`.
* `escapes_green`: from a point of the larger disc off the smaller one a ray goes to the boundary.
* **`exists_stable_system_green`**: the stable system of wide classes for `D_t` without the bushes.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Quadratic MLC.Tiles

noncomputable section

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ}

/-- The disc below a level of the Green function, without the sets `K i`. -/
def surface (c : ℂ) (K : Fin k → Set ℂ) (s : ℝ) : Set ℂ := {z | green_function c z < s} \ ⋃ i, K i

lemma isOpen_surface (hK : ∀ i, IsCompact (K i)) (s : ℝ) : IsOpen (surface c K s) :=
  (isOpen_lt (continuous_green_function c) continuous_const).sdiff (isCompact_iUnion hK).isClosed

lemma isBounded_sublevel (s : ℝ) : Bornology.IsBounded {z | green_function c z < s} := isBounded_iff_forall_norm_le.mpr ⟨_, fun _ hz => norm_le_of_green_le c (le_of_lt hz)⟩

/-- The outside of the disc is connected. -/
lemma isPreconnected_superlevel (hc : c ∈ MandelbrotSet) {s : ℝ} (hs : 0 < s) : IsPreconnected {z | s ≤ green_function c z} := by
  obtain ⟨ψ, h⟩ := exists_isInvBottcher hc
  have e : {z | s ≤ green_function c z} = (fun u => ψ (exp u)) '' {u : ℂ | s ≤ u.re} := by
    ext z; constructor
    · intro hz
      have hz' : s ≤ green_function c z := hz
      obtain ⟨w, hw, rfl⟩ := h.surj z fun hK => by
        have := (green_function_eq_zero_iff_mem_K c z).2 hK
        linarith
      have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
      refine ⟨log w, ?_, by simp only [exp_log hw0]⟩
      show s ≤ (log w).re
      rw [log_re, ← h.green w hw]; exact hz'
    · rintro ⟨u, hu, rfl⟩
      have hu' : s ≤ u.re := hu
      show s ≤ green_function c (ψ (exp u))
      rw [h.green _ (by rw [norm_exp]; exact Real.one_lt_exp_iff.2 (by linarith)), norm_exp, Real.log_exp]; exact hu'
  rw [e]
  refine ((convex_halfSpace_re_ge s).isPreconnected).image _ ?_
  exact h.diff.continuousOn.comp continuous_exp.continuousOn fun u hu => by
    show 1 < ‖exp u‖
    rw [norm_exp]; exact Real.one_lt_exp_iff.2 (hs.trans_le hu)

/-- **A disc without finitely many disjoint full continua** has the properties that the theorems on classes need. -/
theorem holedDomain_green (hc : c ∈ MandelbrotSet) (h3 : 3 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {s : ℝ} (hs : 0 < s) (hKs : ∀ i, K i ⊆ {z | green_function c z < s}) :
    ∃ z₀ Pa, HoledDomain (surface c K s) {z | s ≤ green_function c z} K z₀ Pa := by
  classical
  have hYo := isOpen_surface (c := c) hK s
  have hYb : Bornology.IsBounded (surface c K s) := (isBounded_sublevel s).subset sdiff_subset
  have hE := isPreconnected_superlevel hc hs
  have hEcl : IsClosed {z | s ≤ green_function c z} := isClosed_le continuous_const (continuous_green_function c)
  have hG0 : green_function c 0 < s := by rw [(green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)]; exact hs
  -- the complement of the disc and of some of the sets
  have hcon : ∀ t : Finset (Fin k), IsPreconnected ({z | s ≤ green_function c z} ∪ ⋃ i ∈ t, K i)ᶜ := fun t => by
    induction t using Finset.induction_on with
    | empty =>
      have e : ({z | s ≤ green_function c z} ∪ ⋃ i ∈ (∅ : Finset (Fin k)), K i)ᶜ = {z | green_function c z < s} := by ext z; simp
      rw [e]; exact isPreconnected_sublevel_green hG0
    | insert a t ha ih =>
      have e : {z | s ≤ green_function c z} ∪ ⋃ i ∈ insert a t, K i = ({z | s ≤ green_function c z} ∪ ⋃ i ∈ t, K i) ∪ K a := by
        rw [Finset.set_biUnion_insert]; ext z; simp only [mem_union]; tauto
      rw [e]
      refine Plane.isPreconnected_compl_union (hEcl.union (t.isCompact_biUnion fun i _ => hK i).isClosed) (hK a).isClosed ?_ ih (hKf a)
      refine disjoint_left.2 fun z hz hza => ?_
      rcases hz with hz | hz
      · exact absurd (show green_function c z < s from hKs a hza) (not_lt.2 hz)
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
        exact disjoint_left.1 (hKd i a fun h => ha (h ▸ hi)) hzi hza
  have hYe : surface c K s = ({z | s ≤ green_function c z} ∪ ⋃ i ∈ (Finset.univ : Finset (Fin k)), K i)ᶜ := by
    ext z; simp [surface]
  have hYc : IsPreconnected (surface c K s) := by rw [hYe]; exact hcon _
  have hoff : ∀ i, Disjoint (K i) (surface c K s) := fun i => disjoint_left.2 fun z hz h => h.2 (mem_iUnion.2 ⟨i, hz⟩)
  -- the points near one of the sets
  have hring : ∀ i, ∃ Q, RingCov (surface c K s) (K i) Q := fun i => by
    set O := {z | green_function c z < s} ∩ (⋃ j ∈ (Finset.univ.erase i), K j)ᶜ with hO
    have hOo : IsOpen O := (isOpen_lt (continuous_green_function c) continuous_const).inter ((Finset.univ.erase i).isCompact_biUnion fun j _ => hK j).isClosed.isOpen_compl
    have hKO : K i ⊆ O := fun z hz => ⟨hKs i hz, fun h => by
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hKd j i (Finset.ne_of_mem_erase hj)) hzj hz⟩
    obtain ⟨δ, hδ, h1⟩ := (hK i).exists_thickening_subset_open hOo hKO
    refine exists_ringCov hYo hYb (hK i) (hKc i) (hKf i) (hKn i) (hoff i) hδ fun y hy hlt => ?_
    have h2 := h1 ((mem_thickening_iff_infDist_lt (hKn i).nonempty).2 hlt)
    refine ⟨h2.1, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · exact hy (hji ▸ hj)
    · exact h2.2 (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩, hj⟩)
  choose Pa hPa using hring
  -- a point outside
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, s ≤ green_function c z₀ := by
    by_contra hno
    push Not at hno
    exact NormedSpace.unbounded_univ ℝ ℂ ((isBounded_sublevel (c := c) s).subset fun z _ => hno z)
  refine ⟨z₀, Pa, h3, hYo, hYc, hK, fun i => (hKn i).nonempty, hoff, hKd, hPa, hYb, hKc, hKf, hE, hz₀, fun i => disjoint_left.2 fun z hz hzi => absurd (show green_function c z < s from hKs i hzi) (not_lt.2 hz), disjoint_left.2 fun z hz h => absurd (show green_function c z < s from h.1) (not_lt.2 hz), fun z hz => ?_⟩
  by_cases h : green_function c z < s
  · right
    by_contra hno
    exact hz ⟨h, fun h' => hno (mem_iUnion.1 h')⟩
  · exact .inl (not_lt.1 h)

/-- **Rays go to the boundary.** -/
theorem escapes_green (hc : c ∈ MandelbrotSet) (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) {s s' : ℝ} (hs' : 0 < s') : Escapes (surface c K s) (surface c K s') := by
  refine Escapes.of_path ?_
  obtain ⟨ψ, h⟩ := exists_isInvBottcher hc
  rintro w ⟨⟨hw1, hw2⟩, hw3⟩
  have hw1' : green_function c w < s := hw1
  have hw4 : s' ≤ green_function c w := not_lt.1 fun h => hw3 ⟨h, hw2⟩
  have hwK : w ∉ MLC.Quadratic.K c := fun hK => by have := (green_function_eq_zero_iff_mem_K c w).2 hK; linarith
  obtain ⟨θ, r, hr, rfl⟩ := h.exists_extRay hwK
  rw [h.green_extRay θ hr] at hw1' hw4
  set g : ℝ → ℝ := fun x => r + (s - r) * x with hg
  have hgr : ∀ x ∈ Ico (0 : ℝ) 1, r ≤ g x ∧ g x < s := fun x hx => ⟨by simp only [hg]; nlinarith [hx.1], by simp only [hg]; nlinarith [hx.2]⟩
  have hgG : ∀ x ∈ Ico (0 : ℝ) 1, green_function c (extRay ψ θ (g x)) = g x := fun x hx => h.green_extRay θ (hr.trans_le (hgr x hx).1)
  refine ⟨fun x => extRay ψ θ (g x), (h.extRay_continuousOn θ).comp (by fun_prop) fun x hx => hr.trans_le (hgr x hx).1, by simp [hg], fun x hx => ?_, fun C hC hCc => ?_⟩
  · have h1 := hgG x hx
    have h2 : extRay ψ θ (g x) ∉ ⋃ i, K i := fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      have := (green_function_eq_zero_iff_mem_K c _).2 (hKJ i hi)
      rw [h1] at this; linarith [(hgr x hx).1]
    refine ⟨⟨?_, h2⟩, fun h' => ?_⟩
    · show green_function c _ < s; rw [h1]; exact (hgr x hx).2
    · have h5 : green_function c (extRay ψ θ (g x)) < s' := h'.1
      rw [h1] at h5; linarith [(hgr x hx).1]
  · -- the Green function is bounded away from `s` on a compact set
    rcases C.eq_empty_or_nonempty with rfl | hCn
    · exact ⟨0, ⟨le_rfl, one_pos⟩, notMem_empty _⟩
    obtain ⟨y, hy, hmax⟩ := hCc.exists_isMaxOn hCn (continuous_green_function c).continuousOn
    have hys : green_function c y < s := (hC hy).1
    set m := max (green_function c y) r with hm
    have hms : m < s := max_lt hys hw1'
    have hsr : 0 < s - r := sub_pos.2 hw1'
    have hmr : r ≤ m := le_max_right _ _
    set x := ((m + s) / 2 - r) / (s - r) with hx
    have hx01 : x ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hsr.le, (div_lt_one hsr).2 (by linarith)⟩
    refine ⟨x, hx01, fun hxC => ?_⟩
    have h1 : green_function c (extRay ψ θ (g x)) ≤ green_function c y := hmax hxC
    rw [hgG x hx01] at h1
    have h2 : g x = (m + s) / 2 := by simp only [hg, hx]; field_simp; ring
    rw [h2] at h1
    linarith [le_max_left (green_function c y) r]

/-- **The covering of the preimage.** -/
theorem exists_cover_preimage {f P : ℂ → ℂ} {Y : Set ℂ} (hP : Dom Y P) (hf : Differentiable ℂ f) (hsurj : Function.Surjective f) (hd : ∀ y, f y ∈ Y → deriv f y ≠ 0) (hcov : IsCoveringMapOn f Y) (hsub : f ⁻¹' Y ⊆ Y) :
    ∃ P', IsDiscCov P' (ball 0 1) (f ⁻¹' Y) ∧ ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z := by
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨v, hv⟩ := hsurj (P 0)
  have hvY : v ∈ f ⁻¹' Y := by show f v ∈ Y; rw [hv]; exact hP.cov.maps h0
  obtain ⟨b, hb, hbv⟩ := hP.cov.surjOn hP.isOpen hP.conn ⟨0, h0⟩ (hsub hvY)
  obtain ⟨g, hg, -⟩ := exists_branch hP.cov hf hd hcov hsub (hC.mapsTo h0) (hC.mapsTo hb) (by
    simp only [Function.comp_apply]; rw [uncayley_cayley hb, uncayley_cayley h0, hbv, hv])
  have hcd := differentiableOn_cayley (ζ₁ := 1) norm_one
  have he : ∀ z ∈ ball (0 : ℂ) 1, f (((P ∘ uncayley) ∘ g ∘ cayley 1) z) = P z := fun z hz => by
    have h1 := hg.eq _ (hC.mapsTo hz)
    simp only [Function.comp_apply] at h1 ⊢
    rw [h1, uncayley_cayley hz]
  have hm : MapsTo ((P ∘ uncayley) ∘ g ∘ cayley 1) (ball 0 1) (f ⁻¹' Y) := fun z hz => by
    show f _ ∈ Y; rw [he z hz]; exact hP.cov.maps hz
  exact ⟨_, isDiscCov_of_comp hP.cov hf (fun y hy => hd y hy) (fun _ h => h) (hP.cov.halfPlane.1.comp (hg.holo.comp hcd hC.mapsTo) fun z hz => hg.maps (hC.mapsTo hz)) hm he, he⟩

/-- **The stable system of wide classes for a cycle of bushes.** `K i` are at least three disjoint full continua in the filled Julia set; their union is mapped into itself and contains the critical value. `D_t = {G < 2 ^ (-t)}`, and `Y t` is `D_t` without the `K i`. The islands `I a` are the components of the preimages. -/
theorem exists_stable_system_green (hc : c ∈ MandelbrotSet) (h3 : 3 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) (hinv : MapsTo (fc c) (⋃ i, K i) (⋃ i, K i)) (hcv : c ∈ ⋃ i, K i) :
    ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k) (P : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ), k' ≤ 2 * k ∧ (∀ a, IsCompact (I a) ∧ IsPreconnected (I a) ∧ IsPreconnected (I a)ᶜ ∧ (I a).Nontrivial ∧ MapsTo (fc c) (I a) (K (b a))) ∧ (∀ a a', a ≠ a' → Disjoint (I a) (I a')) ∧ (∀ i y, fc c y ∈ K i → ∃ a, b a = i ∧ y ∈ I a) ∧
      Dom (surface c K 1) P ∧ (∀ i, RingCov (surface c K 1) (K i) (Pa i)) ∧
      ∀ M : ℕ → ℝ≥0∞, (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError ≤ M 0 → (∀ t, (54 * k : ℕ) * (M t + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError ≤ M (t + 1)) → Monotone M →
        ∃ t ≤ 27 * k, ∀ (i j : Fin k) (δ : ℝ → ℂ), IsPath (surface c K ((1 / 2) ^ t)) (K i) (K j) δ → (i = j → ¬ Trivial (surface c K ((1 / 2) ^ t)) (K i) δ) → M t < pathWidth (surface c K ((1 / 2) ^ t)) (K i) (K j) δ →
          ∃ γ, Bridge (surface c K ((1 / 2) ^ (t + 1))) (K i) (K j) γ ∧ SameLifts P (Pa i) (Pa j) γ δ ∧ IsArc (γ '' Icc 0 1) ∧ ∀ (s u : ℝ) (a a' : Fin k'), 0 ≤ s → s < u → u ≤ 1 → γ s ∈ I a → γ u ∈ I a' → MapsTo γ (Ioo s u) (fc c ⁻¹' surface c K ((1 / 2) ^ t)) →
            (a = a' ∧ Trivial (fc c ⁻¹' surface c K ((1 / 2) ^ t)) (I a) (piece γ s u)) ∨
              (IsPath (surface c K ((1 / 2) ^ t)) (K (b a)) (K (b a')) (fc c ∘ piece γ s u) ∧ (b a = b a' → ¬ Trivial (surface c K ((1 / 2) ^ t)) (K (b a)) (fc c ∘ piece γ s u)) ∧ M t < pathWidth (surface c K ((1 / 2) ^ t)) (K (b a)) (K (b a')) (fc c ∘ piece γ s u)) := by
  classical
  obtain ⟨k', I, b, hk, hk', hI, hId, hfib⟩ := exists_islands (c := c) hK hKc hKf hKn hKd
  set r : ℕ → ℝ := fun t => (1 / 2) ^ t with hr
  have hr0 : ∀ t, 0 < r t := fun t => by positivity
  have hrm : ∀ s t, s ≤ t → r t ≤ r s := fun s t h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hG0 : ∀ z ∈ MLC.Quadratic.K c, green_function c z = 0 := fun z hz => (green_function_eq_zero_iff_mem_K c z).2 hz
  have hgf : ∀ z, green_function c (fc c z) = 2 * green_function c z := fun z => by
    have := MLC.Quadratic.green_iterate (c := c) 1 z
    rwa [Function.iterate_one, pow_one] at this
  have hKs : ∀ t i, K i ⊆ {z | green_function c z < r t} := fun t i z hz => by show green_function c z < r t; rw [hG0 z (hKJ i hz)]; exact hr0 t
  have hIG : ∀ a, ∀ z ∈ I a, green_function c z = 0 := fun a z hz => by
    have h1 := hG0 _ (hKJ _ ((hI a).2.2.2.2 hz))
    rw [hgf] at h1; linarith
  have hIs : ∀ t a, I a ⊆ {z | green_function c z < r t} := fun t a z hz => by show green_function c z < r t; rw [hIG a z hz]; exact hr0 t
  have hIU : ∀ z, fc c z ∈ ⋃ i, K i ↔ z ∈ ⋃ a, I a := fun z => by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨a, -, ha⟩ := hfib i z hi
      exact mem_iUnion.2 ⟨a, ha⟩
    · intro h
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨b a, (hI a).2.2.2.2 ha⟩
  -- the preimage of a surface
  have hpre : ∀ t, fc c ⁻¹' surface c K (r t) = surface c I (r (t + 1)) := fun t => by
    ext z
    show (green_function c (fc c z) < r t ∧ fc c z ∉ ⋃ i, K i) ↔ (green_function c z < r (t + 1) ∧ z ∉ ⋃ a, I a)
    rw [hIU, hgf]
    have e : r t = 2 * r (t + 1) := by simp only [hr]; rw [pow_succ]; ring
    rw [e]
    exact and_congr_left fun _ => by constructor <;> intro h <;> linarith
  choose z₀ Pa H using fun t => holedDomain_green hc h3 hK hKc hKf hKn hKd (hr0 t) (hKs t)
  choose z₀' Pa' H' using fun t => holedDomain_green hc (h3.trans hk) (fun a => (hI a).1) (fun a => (hI a).2.1) (fun a => (hI a).2.2.1) (fun a => (hI a).2.2.2.1) hId (hr0 (t + 1)) (hIs (t + 1))
  -- the coverings
  have hne : ∀ t, (surface c K (r t)).Nonempty := fun t => by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : {z | green_function c z < r t} ⊆ ⋃ i, K i := fun z hz => by
      by_contra h2
      have : z ∈ surface c K (r t) := ⟨hz, h2⟩
      rw [h] at this; exact this
    have h2 : {z | green_function c z < r t} = ⋃ i, K i := h1.antisymm (iUnion_subset fun i => hKs t i)
    have h4 : IsClopen {z | green_function c z < r t} := ⟨by rw [h2]; exact (isCompact_iUnion hK).isClosed, isOpen_lt (continuous_green_function c) continuous_const⟩
    have h5 := h4.eq_univ ⟨0, by show green_function c 0 < r t; rw [hG0 0 (zero_mem_K hc)]; exact hr0 t⟩
    exact NormedSpace.unbounded_univ ℝ ℂ (h5 ▸ isBounded_sublevel (c := c) (r t))
  have hP : ∀ t, ∃ P, Dom (surface c K (r t)) P := fun t => by
    obtain ⟨y, hy⟩ := hne t
    obtain ⟨P, h1, -⟩ := exists_discCov_at (isOpen_surface (c := c) hK (r t)) (H t).pieces.bounded hy
    exact ⟨P, (H t).isOpen, (H t).connY, h1⟩
  choose P hP using hP
  have hsub : ∀ s t, s ≤ t → surface c K (r t) ⊆ surface c K (r s) := fun s t h z hz => ⟨lt_of_lt_of_le (show green_function c z < r t from hz.1) (hrm s t h), hz.2⟩
  have hf : Differentiable ℂ (fc c) := differentiable_fc c
  have hfc0 : fc c 0 = c := by rw [fc_eq]; ring
  have hP' : ∀ t, ∃ P', Dom (surface c I (r (t + 1))) P' ∧ ∀ z ∈ ball (0 : ℂ) 1, fc c (P' z) = P t z := fun t => by
    have hd : ∀ y, fc c y ∈ surface c K (r t) → deriv (fc c) y ≠ 0 := fun y hy h0 => by
      -- the critical value is not in the surface
      have h1 : deriv (fc c) y = 2 * y := by
        have e : fc c = fun z => z ^ 2 + c := funext fun z => fc_eq c z
        rw [e]; simp
      rw [h1] at h0
      have h2 : y = 0 := by simpa using h0
      rw [h2, hfc0] at hy
      exact hy.2 hcv
    have hcovm : IsCoveringMapOn (fc c) (surface c K (r t)) := by
      have h1 := isCoveringMapOn_iterate c 1 (isOpen_surface (c := c) hK (r t)) fun j hj hj1 h => by
        have : j = 1 := by omega
        subst this
        rw [Function.iterate_one, hfc0] at h
        exact h.2 hcv
      rwa [Function.iterate_one] at h1
    have hpsub : fc c ⁻¹' surface c K (r t) ⊆ surface c K (r t) := fun z hz => by
      have hz' : green_function c (fc c z) < r t ∧ fc c z ∉ ⋃ i, K i := hz
      rw [hgf] at hz'
      refine ⟨?_, fun h => hz'.2 (hinv h)⟩
      show green_function c z < r t
      linarith [green_function_nonneg c z]
    obtain ⟨P', h1, h2⟩ := exists_cover_preimage (f := fc c) (hP t) hf (fun w => exists_fc_eq c w) hd hcovm hpsub
    rw [hpre t] at h1
    exact ⟨P', ⟨(H' t).isOpen, (H' t).connY, h1⟩, h2⟩
  choose P' hP' he using hP'
  refine ⟨k', I, b, P 0, Pa 0, hk', hI, hId, hfib, ?_, ?_, fun M hM0 hM hMm => ?_⟩
  · have := hP 0; simpa [hr] using this
  · have := (H 0).ringCov; simpa [hr] using this
  have hM' : ∀ t, (27 * k' : ℕ) * (M t + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError ≤ M (t + 1) := fun t => by
    refine le_trans ?_ (hM t)
    have h : ((27 * k' : ℕ) : ℝ≥0∞) ≤ (54 * k : ℕ) := Nat.cast_le.2 (by omega)
    gcongr ?_ * _ + _
  have hmain := exists_stable_system (E := fun t => {z | r t ≤ green_function c z}) (E' := fun t => {z | r (t + 1) ≤ green_function c z}) H hP H' hP' hsub (fun s t _ => escapes_green hc hKJ (hr0 t)) (fun s t h i => ?_) (continuous_fc' c) he (fun a => (hI a).2.2.2.2) hfib hM0 hM' hMm
  · obtain ⟨t, ht, h⟩ := hmain
    refine ⟨t, ht, fun i j δ h1 h2 h4 => ?_⟩
    obtain ⟨γ, g1, g2, g3, g4⟩ := h i j δ h1 h2 h4
    refine ⟨γ, g1, g2, g3, ?_⟩
    have e := hpre t
    simp only [hr] at e
    rw [e]
    exact g4
  · -- near the bushes the domains are the same
    obtain ⟨ε, hε, h1⟩ := (hK i).exists_thickening_subset_open (isOpen_lt (continuous_green_function c) continuous_const) (hKs t i)
    exact ⟨ε, hε, fun y hy hlt => ⟨h1 ((mem_thickening_iff_infDist_lt (hKn i).nonempty).2 hlt), hy.2⟩⟩

end

end MLC.Waves

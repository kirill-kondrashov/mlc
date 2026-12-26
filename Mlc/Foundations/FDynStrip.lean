import Mlc.Foundations.FDynPointSide
import Mlc.Foundations.FDynCriticalSector

/-!
# The orbits that stay in the strip around a rotating fixed point

Let `c ∈ M`, `ψ` an inverse Böttcher coordinate, `t_j = 1/3 + (-1/2)^j / 12` (`innerAngle`), so `t_1 < t_3 < … < 1/3 < … < t_2 <
t_0 = 5/12` and `t_{j+1} = (1 - t_j)/2`. Suppose that the rays `t_j`, `1 - t_j` land together at `w_j` for every `j`, and that
the rays `1/3`, `2/3` land together at a repelling fixed point `z`. Write `In_j` for the side `(t_j, 1 - t_j)` and `Out_j` for
the side `(1 - t_j, 1 + t_j)` of the pair `t_j`.

* `f` maps `In_{j+1}` bijectively onto `Out_j` (`image_fc_ptSide_symm`), so it maps `S = In_1 ∩ Out_2` bijectively onto
  `U = In_1 ∩ Out_0`, a strip around `z` with `closure S ∩ K_c ⊆ U`.
* `U` is connected (`isPreconnected_strip`): a component of the complement of the two graphs is not inside `K_c`, so it contains
  a point of a ray of angle in `(t_1, t_0)` or `(1 - t_0, 1 - t_1)`, and these two sectors have `z` in their closure.
* `eq_of_strip`: the only point of `K_c` in all the `In_{2i+1}` and `Out_{2i}` is `z`. This set is invariant under `f`, and
  `f : S → U` is expanding (`eq_fixed_of_orbit_mem`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- The angle `t_j = 1/3 + (-1/2)^j / 12`. -/
def innerAngle (j : ℕ) : ℝ := 1 / 3 + (-1 / 2) ^ j / 12

lemma innerAngle_succ (j : ℕ) : innerAngle (j + 1) = (1 - innerAngle j) / 2 := by
  unfold innerAngle; rw [pow_succ]; ring

lemma innerAngle_bounds (j : ℕ) : 7 / 24 ≤ innerAngle j ∧ innerAngle j ≤ 5 / 12 := by
  induction j with
  | zero => unfold innerAngle; norm_num
  | succ j ih => rw [innerAngle_succ]; constructor <;> linarith [ih.1, ih.2]

lemma innerAngle_val : innerAngle 0 = 5 / 12 ∧ innerAngle 1 = 7 / 24 ∧ innerAngle 2 = 17 / 48 ∧
    innerAngle 3 = 31 / 96 := by
  unfold innerAngle; norm_num

/-- `t_1` is the smallest angle. -/
lemma innerAngle_one_lt (j : ℕ) : innerAngle 1 < innerAngle (j + 2) := by
  have h1 := innerAngle_succ (j + 1)
  have h2 := innerAngle_succ j
  have h3 := (innerAngle_bounds j).1
  rw [innerAngle_val.2.1]
  linarith

variable {c : ℂ} {ψ : ℂ → ℂ} {z x y : ℂ} {w : ℕ → ℂ}

/-! ## The two sides of a symmetric pair -/

lemma rayGraph_swap (ψ : ℂ → ℂ) (t : ℝ) (v : ℂ) :
    rayGraph ψ (1 - t) (1 + t) v = rayGraph ψ t (1 - t) v := by
  have e : extRay ψ (1 + t) = extRay ψ t := by
    funext s
    have := extRay_add_int ψ t 1 s
    rwa [show t + ((1 : ℤ) : ℝ) = 1 + t by push_cast; ring] at this
  unfold rayGraph
  rw [e]
  ext p
  simp only [mem_ofPred_eq, or_comm (a := p = extRay ψ (1 - t) _)]

/-- A point off the graph is on one of the two sides. -/
lemma IsInvBottcher.ptSide_or (h : IsInvBottcher c ψ) {t : ℝ} (h0 : 0 < t) (h12 : t < 1 / 2) {v : ℂ}
    (h₁ : Tendsto (extRay ψ t) (𝓝[>] 0) (𝓝 v)) (h₂ : Tendsto (extRay ψ (1 - t)) (𝓝[>] 0) (𝓝 v))
    (hx : x ∉ rayGraph ψ t (1 - t) v) : PtSide ψ t (1 - t) v x ∨ PtSide ψ (1 - t) (1 + t) v x := by
  obtain ⟨φ, s, hs, h | h, hJ⟩ := h.exists_joinedOff_sector (by linarith) (by linarith) h₁ h₂ hx
  · exact Or.inl ⟨φ, s, hs, h.1, h.2, hJ⟩
  · exact Or.inr ⟨φ, s, hs, h.1, by linarith [h.2], by rwa [rayGraph_swap]⟩

/-- The two sides are disjoint. -/
lemma IsInvBottcher.not_ptSide_and (h : IsInvBottcher c ψ) {t : ℝ} (h0 : 0 < t) (_h12 : t < 1 / 2) {v : ℂ}
    (h₁ : Tendsto (extRay ψ t) (𝓝[>] 0) (𝓝 v)) (h₂ : Tendsto (extRay ψ (1 - t)) (𝓝[>] 0) (𝓝 v))
    (hi : PtSide ψ t (1 - t) v x) (ho : PtSide ψ (1 - t) (1 + t) v x) : False := by
  obtain ⟨φ, s, hs, h1, h2, hJ⟩ := hi
  obtain ⟨φ', s', hs', h1', h2', hJ'⟩ := ho
  rw [rayGraph_swap] at hJ'
  exact h.noPathAvoiding_rayGraph (by linarith) (by linarith) h₁ h₂ ⟨h1, h2⟩ ⟨h1', by linarith⟩ hs hs'
    (hJ.symm.trans hJ')

/-- **A point outside an inner side is mapped outside its image.** Let `1/4 < θ < a < 1/2`, let the rays `θ`, `1 - θ` land at
`u` and the rays `a`, `1 - a` at `v ≠ u`. If `x` is on the side `(θ, 1 - θ)`, off the graph of the pair `a` and not on the
side `(a, 1 - a)`, then `f(x)` is off the graph of the image pair and not on its side `(2a, 2 - 2a)`. -/
theorem fc_not_mem_side (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {θ a : ℝ} {u v : ℂ} (h14 : 1 / 4 < θ)
    (hθa : θ < a) (ha : a < 1 / 2) (hu₁ : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 u))
    (hu₂ : Tendsto (extRay ψ (1 - θ)) (𝓝[>] 0) (𝓝 u)) (hv₁ : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 v))
    (hv₂ : Tendsto (extRay ψ (1 - a)) (𝓝[>] 0) (𝓝 v)) (hne : v ≠ u) (hx : PtSide ψ θ (1 - θ) u x)
    (hΓ : x ∉ rayGraph ψ a (1 - a) v) (hi : ¬ PtSide ψ a (1 - a) v x) :
    fc c x ∉ rayGraph ψ (2 * a) (2 - 2 * a) (fc c v) ∧ ¬ PtSide ψ (2 * a) (2 - 2 * a) (fc c v) (fc c x) := by
  constructor
  · intro hx'
    rw [show 2 - 2 * a = 2 * (1 - a) by ring] at hx'
    rcases mem_or_neg_mem_rayGraph_of_fc h hx' with e | e
    · exact hΓ e
    · exact PtSide.not_neg_of_lt h hc (by linarith) hu₁ hu₂ hx
        (h.ptSide_of_mem_rayGraph (by linarith) hu₁ ⟨hθa, by linarith⟩ ⟨by linarith, by linarith⟩ hv₁ hne e)
  · intro ho
    obtain ⟨x', hx', e⟩ : fc c x ∈ fc c '' {p | PtSide ψ a (1 - a) v p} := by
      rw [image_fc_ptSide_symm h hc (by linarith) ha hv₁ hv₂]; exact ho
    have : x' = x := injOn_fc_ptSide h hc (by linarith) hu₁ hu₂
      (PtSide.mono_symm h hc (by linarith) hθa ha hv₁ hv₂ hu₂ hx') hx e
    exact hi (this ▸ hx')

/-! ## The pairs `t_j` -/

/-- The data of the strip: the rays `t_j`, `1 - t_j` land at `w_j`, the rays `1/3`, `2/3` at the fixed point `z ≠ 0`. -/
structure StripData (c : ℂ) (ψ : ℂ → ℂ) (w : ℕ → ℂ) (z : ℂ) : Prop where
  inv : IsInvBottcher c ψ
  mem : c ∈ MandelbrotSet
  land₁ : ∀ j, Tendsto (extRay ψ (innerAngle j)) (𝓝[>] 0) (𝓝 (w j))
  land₂ : ∀ j, Tendsto (extRay ψ (1 - innerAngle j)) (𝓝[>] 0) (𝓝 (w j))
  third₁ : Tendsto (extRay ψ (1 / 3)) (𝓝[>] 0) (𝓝 z)
  third₂ : Tendsto (extRay ψ (2 / 3)) (𝓝[>] 0) (𝓝 z)
  fix : fc c z = z
  ne_zero : z ≠ 0

/-- The side `(t_j, 1 - t_j)`. -/
def InS (ψ : ℂ → ℂ) (w : ℕ → ℂ) (j : ℕ) (x : ℂ) : Prop := PtSide ψ (innerAngle j) (1 - innerAngle j) (w j) x

/-- The side `(1 - t_j, 1 + t_j)`. -/
def OutS (ψ : ℂ → ℂ) (w : ℕ → ℂ) (j : ℕ) (x : ℂ) : Prop := PtSide ψ (1 - innerAngle j) (1 + innerAngle j) (w j) x

namespace StripData

lemma land₃ (D : StripData c ψ w z) (j : ℕ) : Tendsto (extRay ψ (1 + innerAngle j)) (𝓝[>] 0) (𝓝 (w j)) := by
  have := tendsto_extRay_add_int 1 (D.land₁ j)
  rwa [show innerAngle j + ((1 : ℤ) : ℝ) = 1 + innerAngle j by push_cast; ring] at this

lemma not_both (D : StripData c ψ w z) {j : ℕ} (hi : InS ψ w j x) (ho : OutS ψ w j x) : False :=
  D.inv.not_ptSide_and (by linarith [(innerAngle_bounds j).1]) (by linarith [(innerAngle_bounds j).2])
    (D.land₁ j) (D.land₂ j) hi ho

lemma cover (D : StripData c ψ w z) (j : ℕ) (hx : x ∉ rayGraph ψ (innerAngle j) (1 - innerAngle j) (w j)) :
    InS ψ w j x ∨ OutS ψ w j x :=
  D.inv.ptSide_or (by linarith [(innerAngle_bounds j).1]) (by linarith [(innerAngle_bounds j).2])
    (D.land₁ j) (D.land₂ j) hx

lemma fc_w (D : StripData c ψ w z) (j : ℕ) : fc c (w (j + 1)) = w j := by
  have h1 := D.inv.tendsto_extRay_double (D.land₁ (j + 1))
  rw [show 2 * innerAngle (j + 1) = 1 - innerAngle j by rw [innerAngle_succ]; ring] at h1
  exact tendsto_nhds_unique h1 (D.land₂ j)

lemma iterate_w (D : StripData c ψ w z) (i j : ℕ) : (fc c)^[i] (w (j + i)) = w j := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ← add_assoc, D.fc_w, ih]

lemma fc_w_zero (D : StripData c ψ w z) : fc c (w 0) = -z := by
  have h1 := D.inv.tendsto_extRay_double (D.land₁ 0)
  have h2 := D.inv.tendsto_extRay_add_half D.mem D.third₁
  rw [show 2 * innerAngle 0 = 1 / 3 + 1 / 2 by rw [innerAngle_val.1]; norm_num] at h1
  exact tendsto_nhds_unique h1 h2

lemma w_zero_ne (D : StripData c ψ w z) : w 0 ≠ z := by
  intro e
  have h := D.fc_w_zero
  rw [e, D.fix] at h
  exact D.ne_zero (self_eq_neg.1 h)

lemma w_ne_z (D : StripData c ψ w z) (j : ℕ) : w j ≠ z := by
  intro e
  have h := D.iterate_w j 0
  rw [zero_add, e, Function.iterate_fixed D.fix] at h
  exact D.w_zero_ne h.symm

/-- The landing points `w_j` are distinct: `w_0` is not periodic. -/
lemma w_ne (D : StripData c ψ w z) (j i : ℕ) : w (j + (i + 1)) ≠ w j := by
  intro e
  have h : w (i + 1) = w 0 := by
    have h1 := D.iterate_w j (i + 1)
    have h2 := D.iterate_w j 0
    rw [show i + 1 + j = j + (i + 1) by ring, e] at h1
    rw [zero_add] at h2
    exact h1.symm.trans h2
  have h1 := D.iterate_w (i + 1) 0
  rw [zero_add, h] at h1
  have h2 : (fc c)^[i + 1 + (i + 1)] (w 0) = w 0 := by rw [Function.iterate_add_apply, h1, h1]
  rw [show i + 1 + (i + 1) = 2 * i + 1 + 1 by ring, Function.iterate_succ_apply, D.fc_w_zero,
    Function.iterate_succ_apply, fc_neg, D.fix, Function.iterate_fixed D.fix] at h2
  exact D.w_zero_ne h2.symm

/-- **`f` maps `In_{j+1}` onto `Out_j`.** -/
lemma image_in (D : StripData c ψ w z) (j : ℕ) : fc c '' {x | InS ψ w (j + 1) x} = {x | OutS ψ w j x} := by
  have h := image_fc_ptSide_symm D.inv D.mem (θ := innerAngle (j + 1)) (by linarith [(innerAngle_bounds (j + 1)).1])
    (by linarith [(innerAngle_bounds (j + 1)).2]) (D.land₁ _) (D.land₂ _)
  rwa [D.fc_w, show 2 - 2 * innerAngle (j + 1) = 1 + innerAngle j by rw [innerAngle_succ]; ring,
    show 2 * innerAngle (j + 1) = 1 - innerAngle j by rw [innerAngle_succ]; ring] at h

lemma out_of_in (D : StripData c ψ w z) {j : ℕ} (hx : InS ψ w (j + 1) x) : OutS ψ w j (fc c x) := by
  have : fc c x ∈ {x | OutS ψ w j x} := D.image_in j ▸ mem_image_of_mem (fc c) hx
  exact this

lemma injOn_in (D : StripData c ψ w z) (j : ℕ) : InjOn (fc c) {x | InS ψ w j x} :=
  injOn_fc_ptSide D.inv D.mem (by linarith [(innerAngle_bounds j).1])
    (D.land₁ _) (D.land₂ _)

lemma not_in_neg (D : StripData c ψ w z) {j : ℕ} (hx : InS ψ w j x) : ¬ InS ψ w j (-x) :=
  PtSide.not_neg_of_lt D.inv D.mem (by linarith [(innerAngle_bounds j).1])
    (D.land₁ _) (D.land₂ _) hx

lemma in_mono (D : StripData c ψ w z) {i j : ℕ} (hij : innerAngle i < innerAngle j) (hx : InS ψ w j x) :
    InS ψ w i x :=
  PtSide.mono_symm D.inv D.mem (by linarith [(innerAngle_bounds i).1]) hij (by linarith [(innerAngle_bounds j).2])
    (D.land₁ j) (D.land₂ j) (D.land₂ i) hx

lemma out_mono (D : StripData c ψ w z) {i j : ℕ} (hij : innerAngle i < innerAngle j) (hx : OutS ψ w i x) :
    OutS ψ w j x :=
  PtSide.mono D.inv D.mem (by linarith) (by linarith) (by linarith [(innerAngle_bounds j).2]) (D.land₂ i)
    (D.land₃ i) (D.land₃ j) hx

/-- The graph of an inner pair lies in the inner side. -/
lemma in_of_mem_graph (D : StripData c ψ w z) {i j : ℕ} (hij : innerAngle i < innerAngle j) (hne : w j ≠ w i)
    (hx : x ∈ rayGraph ψ (innerAngle j) (1 - innerAngle j) (w j)) : InS ψ w i x := by
  have hi := innerAngle_bounds i
  have hj := innerAngle_bounds j
  exact D.inv.ptSide_of_mem_rayGraph (by linarith) (D.land₁ i) ⟨hij, by linarith⟩ ⟨by linarith, by linarith⟩
    (D.land₁ j) hne hx

/-- The graph of an outer pair lies in the outer side. -/
lemma out_of_mem_graph (D : StripData c ψ w z) {i j : ℕ} (hij : innerAngle i < innerAngle j) (hne : w i ≠ w j)
    (hx : x ∈ rayGraph ψ (innerAngle i) (1 - innerAngle i) (w i)) : OutS ψ w j x := by
  have hi := innerAngle_bounds i
  have hj := innerAngle_bounds j
  rw [← rayGraph_swap] at hx
  exact D.inv.ptSide_of_mem_rayGraph (by linarith) (D.land₂ j) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (D.land₂ i) hne hx

/-- A point of `In_1 ∩ Out_{j+2}` is mapped into `In_{j+1}`. -/
lemma in_of_in_out (D : StripData c ψ w z) {j : ℕ} (h1 : InS ψ w 1 x) (h2 : OutS ψ w (j + 2) x) :
    InS ψ w (j + 1) (fc c x) := by
  have h := fc_not_mem_side D.inv D.mem (by linarith [(innerAngle_bounds 1).1]) (innerAngle_one_lt j)
    (by linarith [(innerAngle_bounds (j + 2)).2]) (D.land₁ 1) (D.land₂ 1) (D.land₁ (j + 2)) (D.land₂ (j + 2))
    (by rw [show j + 2 = 1 + (j + 1) by ring]; exact D.w_ne 1 j) h1
    (fun e => PtSide.not_mem h2 (by rwa [rayGraph_swap])) (fun hi => D.not_both hi h2)
  rw [D.fc_w, show 2 - 2 * innerAngle (j + 2) = 1 + innerAngle (j + 1) by rw [innerAngle_succ (j + 1)]; ring,
    show 2 * innerAngle (j + 2) = 1 - innerAngle (j + 1) by rw [innerAngle_succ (j + 1)]; ring, rayGraph_swap] at h
  exact (D.cover (j + 1) h.1).resolve_right h.2

lemma z_in (D : StripData c ψ w z) : InS ψ w 1 z := by
  have e := innerAngle_val.2.1
  exact D.inv.ptSide_of_landing (by linarith) (D.land₁ 1) (φ := 1 / 3) (by linarith) (by linarith) D.third₁
    (D.w_ne_z 1).symm

lemma z_out {i : ℕ} (D : StripData c ψ w z) (hi : 1 / 3 < innerAngle i) : OutS ψ w i z :=
  D.inv.ptSide_of_landing (by linarith [(innerAngle_bounds i).2]) (D.land₂ i) (φ := 2 / 3) (by linarith)
    (by linarith) D.third₂ (D.w_ne_z i).symm

/-! ## The strip is connected -/

/-- **The strip `In_1 ∩ Out_0` is connected.** -/
theorem isPreconnected_strip (D : StripData c ψ w z) : IsPreconnected {x | InS ψ w 1 x ∧ OutS ψ w 0 x} := by
  have e0 := innerAngle_val.1
  have e1 := innerAngle_val.2.1
  set Γ₀ := rayGraph ψ (innerAngle 0) (1 - innerAngle 0) (w 0) with hΓ₀
  set Γ₁ := rayGraph ψ (innerAngle 1) (1 - innerAngle 1) (w 1) with hΓ₁
  set U := {x | InS ψ w 1 x ∧ OutS ψ w 0 x} with hU
  have hzU : z ∈ U := ⟨D.z_in, D.z_out (by rw [e0]; norm_num)⟩
  have hUN : U ⊆ (Γ₀ ∪ Γ₁)ᶜ := by
    rintro x ⟨h1, h2⟩ (h | h)
    · exact PtSide.not_mem h2 (by rwa [rayGraph_swap])
    · exact PtSide.not_mem h1 h
  have hcl : IsClosed (Γ₀ ∪ Γ₁) := (D.inv.toExt.isClosed_rayGraph (D.land₁ 0) (D.land₂ 0)).union
    (D.inv.toExt.isClosed_rayGraph (D.land₁ 1) (D.land₂ 1))
  have hΓK : (Γ₀ ∪ Γ₁) ∩ K c ⊆ {w 0, w 1} := by
    rintro y ⟨(hy | ⟨s, hs, hy | hy⟩) | (hy | ⟨s, hs, hy | hy⟩), hyK⟩
    · exact Or.inl hy
    · exact absurd hyK (hy ▸ D.inv.extRay_not_mem _ hs)
    · exact absurd hyK (hy ▸ D.inv.extRay_not_mem _ hs)
    · exact Or.inr hy
    · exact absurd hyK (hy ▸ D.inv.extRay_not_mem _ hs)
    · exact absurd hyK (hy ▸ D.inv.extRay_not_mem _ hs)
  -- a sector whose rays are in `U`, with `z` in its closure
  have hsec : ∀ a b φ₀ : ℝ, a < φ₀ → φ₀ < b → Tendsto (extRay ψ φ₀) (𝓝[>] 0) (𝓝 z) →
      (∀ φ s, a < φ → φ < b → 0 < s → extRay ψ φ s ∈ U) → ∀ φ s, a < φ → φ < b → 0 < s →
      extRay ψ φ s ∈ connectedComponentIn (Γ₀ ∪ Γ₁)ᶜ z := by
    intro a b φ₀ h1 h2 hz hin φ s hφ1 hφ2 hs
    set E : Set ℂ := (fun p : ℝ × ℝ => extRay ψ p.1 p.2) '' (Ioo a b ×ˢ Ioi 0) with hE
    have hEc : IsPreconnected E := ((convex_Ioo a b).prod (convex_Ioi 0)).isPreconnected.image _
      (D.inv.toExt.continuousOn_extRay2.mono fun p hp => hp.2)
    have hzE : z ∈ closure E := by
      refine mem_closure_of_tendsto hz ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨(φ₀, s), ⟨⟨h1, h2⟩, hs⟩, rfl⟩
    have hEz : IsPreconnected (insert z E) :=
      hEc.subset_closure (subset_insert _ _) (insert_subset hzE subset_closure)
    refine hEz.subset_connectedComponentIn (mem_insert _ _) ?_ (mem_insert_of_mem _ ⟨(φ, s), ⟨⟨hφ1, hφ2⟩, hs⟩, rfl⟩)
    refine insert_subset (hUN hzU) ?_
    rintro _ ⟨⟨ξ, r⟩, ⟨⟨h1, h2⟩, hr⟩, rfl⟩
    exact hUN (hin ξ r h1 h2 hr)
  have hA : ∀ φ s, innerAngle 1 < φ → φ < innerAngle 0 → 0 < s → extRay ψ φ s ∈ U := by
    intro φ s h1 h2 hs
    refine ⟨D.inv.ptSide_extRay (by linarith) (D.land₁ 1) h1 (by linarith) hs, ?_⟩
    have := extRay_add_int ψ φ 1 s
    rw [← this]
    exact D.inv.ptSide_extRay (by linarith) (D.land₂ 0) (by push_cast; linarith) (by push_cast; linarith) hs
  have hB : ∀ φ s, 1 - innerAngle 0 < φ → φ < 1 - innerAngle 1 → 0 < s → extRay ψ φ s ∈ U := by
    intro φ s h1 h2 hs
    exact ⟨D.inv.ptSide_extRay (by linarith) (D.land₁ 1) (by linarith) h2 hs,
      D.inv.ptSide_extRay (by linarith) (D.land₂ 0) h1 (by linarith) hs⟩
  have hUeq : U = connectedComponentIn (Γ₀ ∪ Γ₁)ᶜ z := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨y, hyK, q, hq0, hq1, hq⟩ := exists_joinedOff_not_mem_of_countable hcl (filled_julia_set_compact c)
        ((Set.toFinite {w 0, w 1}).countable) hΓK (hUN hx)
      -- `y` is in `U`
      have hy1 : InS ψ w 1 y := PtSide.of_joinedOff
        (JoinedOff.symm ⟨q, hq0, hq1, fun t ht => hq t (Or.inr ht)⟩) hx.1
      have hy0 : OutS ψ w 0 y := PtSide.of_joinedOff
        (JoinedOff.symm ⟨q, hq0, hq1, fun t ht => hq t (Or.inl (by rwa [rayGraph_swap] at ht))⟩) hx.2
      suffices hyC : y ∈ connectedComponentIn (Γ₀ ∪ Γ₁)ᶜ z by
        have hr : range q ⊆ connectedComponentIn (Γ₀ ∪ Γ₁)ᶜ z := by
          rw [connectedComponentIn_eq hyC]
          exact (isPreconnected_range q.continuous).subset_connectedComponentIn ⟨1, hq1⟩
            (by rintro _ ⟨t, rfl⟩; exact hq t)
        exact hr ⟨0, hq0⟩
      obtain ⟨φ', s, hs, rfl⟩ := exists_extRay_of_not_mem_K D.inv hyK
      -- reduce the angle
      set m : ℤ := ⌊φ' - innerAngle 1⌋ with hm
      obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = φ' - m := ⟨_, rfl⟩
      have hφ1 : innerAngle 1 ≤ φ := by have := Int.floor_le (φ' - innerAngle 1); rw [hφ]; linarith
      have hφ2 : φ < innerAngle 1 + 1 := by have := Int.lt_floor_add_one (φ' - innerAngle 1); rw [hφ]; linarith
      have hrep : extRay ψ φ' s = extRay ψ φ s := by
        rw [← extRay_add_int ψ φ m s]; congr 1; rw [hφ]; ring
      rw [hrep] at hy0 hy1 ⊢
      have hφ1' : innerAngle 1 < φ := by
        refine hφ1.lt_of_ne fun e => PtSide.not_mem hy1 (Or.inr ⟨s, hs, Or.inl (by rw [e])⟩)
      have hφ2' : φ < 1 - innerAngle 1 := by
        by_contra hle
        rcases (not_lt.1 hle).eq_or_lt with e | e
        · exact PtSide.not_mem hy1 (Or.inr ⟨s, hs, Or.inr (by rw [e])⟩)
        · exact D.not_both hy1 (D.inv.ptSide_extRay (by linarith) (D.land₂ 1) e (by linarith) hs)
      rcases lt_trichotomy φ (innerAngle 0) with e | e | e
      · exact hsec _ _ (1 / 3) (by linarith) (by linarith) D.third₁ hA φ s hφ1' e hs
      · refine (PtSide.not_mem hy0 ?_).elim
        rw [rayGraph_swap, e]
        exact Or.inr ⟨s, hs, Or.inl rfl⟩
      rcases lt_trichotomy φ (1 - innerAngle 0) with e' | e' | e'
      · exact (D.not_both (D.inv.ptSide_extRay (by linarith) (D.land₁ 0) e e' hs) hy0).elim
      · exact (PtSide.not_mem hy0 (Or.inr ⟨s, hs, Or.inl (by rw [e'])⟩)).elim
      · exact hsec _ _ (2 / 3) (by linarith) (by linarith) D.third₂ hB φ s e' hφ2' hs
    · intro x hx
      have hCo : IsOpen (connectedComponentIn (Γ₀ ∪ Γ₁)ᶜ z) := hcl.isOpen_compl.connectedComponentIn
      obtain ⟨γ, hγ⟩ := ((hCo.isConnected_iff_isPathConnected).1
        ⟨⟨x, hx⟩, isPreconnected_connectedComponentIn⟩).joinedIn x hx z (mem_connectedComponentIn (hUN hzU))
      have hγ' : ∀ t, γ t ∉ Γ₀ ∪ Γ₁ := fun t => connectedComponentIn_subset _ _ (hγ t)
      exact ⟨PtSide.of_joinedOff ⟨γ.toContinuousMap, γ.source, γ.target, fun t ht => hγ' t (Or.inr ht)⟩ hzU.1,
        PtSide.of_joinedOff ⟨γ.toContinuousMap, γ.source, γ.target,
          fun t ht => hγ' t (Or.inl (by rwa [rayGraph_swap] at ht))⟩ hzU.2⟩
  rw [hUeq]
  exact isPreconnected_connectedComponentIn

lemma isOpen_in (D : StripData c ψ w z) (j : ℕ) : IsOpen {x | InS ψ w j x} :=
  D.inv.isOpen_ptSide (by linarith [(innerAngle_bounds j).2]) (by linarith [(innerAngle_bounds j).1])
    (D.land₁ j) (D.land₂ j)

lemma isOpen_out (D : StripData c ψ w z) (j : ℕ) : IsOpen {x | OutS ψ w j x} :=
  D.inv.isOpen_ptSide (by linarith [(innerAngle_bounds j).1]) (by linarith [(innerAngle_bounds j).2])
    (D.land₂ j) (D.land₃ j)

/-- **Rigidity in the strip.** The only point of `K_c` that is on the inner side of all the pairs `t_{2i+1} < 1/3` and on the
outer side of all the pairs `t_{2i} > 1/3` is the repelling fixed point `z`. -/
theorem eq_of_strip (D : StripData c ψ w z) (hrep : 1 < ‖2 * z‖) {p : ℂ} (hpK : p ∈ K c)
    (hin : ∀ i, InS ψ w (2 * i + 1) p) (hout : ∀ i, OutS ψ w (2 * i) p) : p = z := by
  obtain ⟨e0, e1, e2, e3⟩ := innerAngle_val
  have h20 : innerAngle 2 < innerAngle 0 := by rw [e0, e2]; norm_num
  have h13 : innerAngle 1 < innerAngle 3 := by rw [e1, e3]; norm_num
  have h12 : innerAngle 1 < innerAngle 2 := by rw [e1, e2]; norm_num
  have horb : ∀ k, (fc c)^[k] p ∈ K c ∧ (∀ i, InS ψ w (2 * i + 1) ((fc c)^[k] p)) ∧
      ∀ i, OutS ψ w (2 * i) ((fc c)^[k] p) := by
    intro k
    induction k with
    | zero => exact ⟨hpK, hin, hout⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨fc_mem_K_iff.2 h1, fun i => D.in_of_in_out (h2 0) (h3 (i + 1)), fun i => D.out_of_in (h2 i)⟩
  have hSU : {x | InS ψ w 1 x ∧ OutS ψ w 2 x} ⊆ {x | InS ψ w 1 x ∧ OutS ψ w 0 x} :=
    fun x hx => ⟨hx.1, D.out_mono h20 hx.2⟩
  have himg : fc c '' {x | InS ψ w 1 x ∧ OutS ψ w 2 x} = {x | InS ψ w 1 x ∧ OutS ψ w 0 x} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨D.in_of_in_out h1 h2, D.out_of_in h1⟩
    · rintro y ⟨h1, h2⟩
      obtain ⟨x, hx, rfl⟩ : y ∈ fc c '' {x | InS ψ w (0 + 1) x} := by rw [D.image_in]; exact h2
      refine ⟨x, ⟨hx, (D.cover 2 fun hΓ => ?_).resolve_left fun hi => D.not_both h1 (D.out_of_in hi)⟩, rfl⟩
      have := fc_mem_rayGraph D.inv hΓ
      rw [show 2 * (1 - innerAngle 2) = 2 - 2 * innerAngle 2 by ring] at this
      rw [D.fc_w, show 2 - 2 * innerAngle 2 = 1 + innerAngle 1 by rw [e1, e2]; norm_num,
        show 2 * innerAngle 2 = 1 - innerAngle 1 by rw [e1, e2]; norm_num, rayGraph_swap] at this
      exact PtSide.not_mem h1 this
  have hd : ∀ x, deriv (fc c) x = 2 * x := fun x => by
    have h : HasDerivAt (fun x : ℂ => x ^ 2 + c) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).add_const c
    exact h.deriv
  have hgr : ∀ j, ∀ x ∈ K c, x ∈ rayGraph ψ (innerAngle j) (1 - innerAngle j) (w j) → x = w j := by
    rintro j x hxK (e | ⟨s, hs, e | e⟩)
    · exact e
    · exact (D.inv.extRay_not_mem _ hs (e ▸ hxK)).elim
    · exact (D.inv.extRay_not_mem _ hs (e ▸ hxK)).elim
  refine eq_fixed_of_orbit_mem (g := green_function c) (h := fc c) (S := {x | InS ψ w 1 x ∧ OutS ψ w 2 x})
    (U := {x | InS ψ w 1 x ∧ OutS ψ w 0 x}) (L := K c ∩ ({x | OutS ψ w 3 x}ᶜ ∩ {x | InS ψ w 2 x}ᶜ))
    (by unfold fc; fun_prop) ((D.isOpen_in 1).inter (D.isOpen_out 2)) ((D.isOpen_in 1).inter (D.isOpen_out 0))
    D.isPreconnected_strip hSU ((D.injOn_in 1).mono fun x hx => hx.1) himg ?_ (continuous_green_function c)
    (green_function_nonneg c) PuzzleBase.green_fc
    (fun B => ⟨_, fun x hx => norm_le_of_green_le c hx⟩) ⟨D.z_in, D.z_out (by rw [e2]; norm_num)⟩ D.fix
    (by rwa [hd]) (fun k => ⟨(horb k).2.1 0, (horb k).2.2 1⟩)
    ((filled_julia_set_compact c).inter_right
      ((D.isOpen_out 3).isClosed_compl.inter (D.isOpen_in 2).isClosed_compl)) ?_
    fun k => ⟨(horb k).1, fun ho => D.not_both ((horb k).2.1 1) ho, fun hi => D.not_both hi ((horb k).2.2 1)⟩
  · rintro x ⟨h1, -⟩ e
    rw [hd] at e
    have hx0 : x = 0 := by simpa using e
    subst hx0
    exact D.not_in_neg h1 (by rwa [neg_zero])
  · rintro x ⟨hxK, h3, h2⟩
    constructor
    · by_cases hΓ : x ∈ rayGraph ψ (innerAngle 3) (1 - innerAngle 3) (w 3)
      · exact D.in_of_mem_graph h13 (D.w_ne 1 1) hΓ
      · exact D.in_mono h13 ((D.cover 3 hΓ).resolve_right h3)
    · by_cases hΓ : x ∈ rayGraph ψ (innerAngle 2) (1 - innerAngle 2) (w 2)
      · exact D.out_of_mem_graph h20 (D.w_ne 0 1) hΓ
      · exact D.out_mono h20 ((D.cover 2 hΓ).resolve_left h2)

end StripData

end

end MLC.Quadratic

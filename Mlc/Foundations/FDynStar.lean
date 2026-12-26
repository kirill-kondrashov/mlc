import Mlc.Foundations.FDynPointSide
import Mlc.Foundations.FDynCriticalSector

/-!
# The orbits that stay near a fixed point with three rays

Let `c ∈ M`, `ψ` an inverse Böttcher coordinate, and let the rays `1/7`, `2/7`, `4/7` land at a repelling fixed point `α`. Put
`e_k = 1/(56 · 8^k)` (`starE`) and suppose that, for every `k`, the pairs of rays
`C_k = (1/7 + e_k, 2/7 - e_k)`, `B_k = 2C_k = (2/7 + 2e_k, 4/7 - 2e_k)`, `A_k = 2B_k = (4/7 + 4e_k, 8/7 - 4e_k)`
land together, at `w_k`, `v_k`, `u_k` (`StarData`). These pairs are inside the three sectors at `α` and converge to their sides;
`2A_{k+1} = C_k` modulo `1`, and `u_0 = -α`. Write `Out` for the side of a pair that contains `α`.

* `isPreconnected_of_rays`: a union of components of the complement of finitely many rays is connected if each ray in it is in a
  sector that has a given point `α` in its closure.
* The domain `U = Out A_0 ∩ Out B_0 ∩ Out C_0` is connected (`StarData.isPreconnected_star`), and `f` maps
  `S = {x ∈ Out A_1 | f(x) ∈ U} ⊆ U` bijectively onto `U`, since it maps `Out A_1` bijectively onto `Out C_0`.
* **`StarData.eq_of_star`**: the only point of `K_c` that is not inside any of the pairs `A_k`, `B_k`, `C_k` is `α`. This set of
  points is invariant under `f`, and `f : S → U` is expanding (`eq_fixed_of_orbit_mem`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c α : ℂ} {ψ : ℂ → ℂ} {x y : ℂ}

/-! ## The two sides of a general pair -/

section Pair

variable {a b : ℝ} {p : ℂ}

/-- The graph of the pair `(b, a + 1)` is that of the pair `(a, b)`. -/
lemma rayGraph_opposite (ψ : ℂ → ℂ) (a b : ℝ) (p : ℂ) : rayGraph ψ b (a + 1) p = rayGraph ψ a b p := by
  have e : extRay ψ (a + 1) = extRay ψ a := by
    funext s
    have := extRay_add_int ψ a 1 s
    push_cast at this
    exact this
  unfold rayGraph
  rw [e]
  ext q
  simp only [mem_ofPred_eq, or_comm (a := q = extRay ψ b _)]

lemma tendsto_extRay_add_one (h : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 p)) :
    Tendsto (extRay ψ (a + 1)) (𝓝[>] 0) (𝓝 p) := by
  have := tendsto_extRay_add_int 1 h
  push_cast at this
  exact this

/-- A point off the graph is on one of the two sides. -/
lemma IsInvBottcher.ptSide_or_opposite (h : IsInvBottcher c ψ) (hab : a < b) (hba : b < a + 1)
    (h₁ : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 p)) (h₂ : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 p))
    (hx : x ∉ rayGraph ψ a b p) : PtSide ψ a b p x ∨ PtSide ψ b (a + 1) p x := by
  obtain ⟨φ, s, hs, h | h, hJ⟩ := h.exists_joinedOff_sector hab hba h₁ h₂ hx
  · exact Or.inl ⟨φ, s, hs, h.1, h.2, hJ⟩
  · exact Or.inr ⟨φ, s, hs, h.1, h.2, by rwa [rayGraph_opposite]⟩

/-- The two sides are disjoint. -/
lemma IsInvBottcher.not_ptSide_opposite (h : IsInvBottcher c ψ) (hab : a < b) (hba : b < a + 1)
    (h₁ : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 p)) (h₂ : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 p))
    (hi : PtSide ψ a b p x) (ho : PtSide ψ b (a + 1) p x) : False := by
  obtain ⟨φ, s, hs, h1, h2, hJ⟩ := hi
  obtain ⟨φ', s', hs', h1', h2', hJ'⟩ := ho
  rw [rayGraph_opposite] at hJ'
  exact h.noPathAvoiding_rayGraph hab hba h₁ h₂ ⟨h1, h2⟩ ⟨h1', h2'⟩ hs hs' (hJ.symm.trans hJ')

/-- A ray of the opposite sector, with an integer shift, is on the opposite side. -/
lemma IsInvBottcher.opposite_extRay (h : IsInvBottcher c ψ) (hab : a < b)
    (h₂ : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 p)) (m : ℤ) {φ s : ℝ} (h1 : b + m < φ) (h2 : φ < a + 1 + m) (hs : 0 < s) :
    PtSide ψ b (a + 1) p (extRay ψ φ s) := by
  have e : extRay ψ φ s = extRay ψ (φ - m) s := by
    rw [← extRay_add_int ψ (φ - m) m s, sub_add_cancel]
  rw [e]
  exact h.ptSide_extRay (by linarith) h₂ (by linarith) (by linarith) hs

/-- The angle of a ray on the opposite side is outside the sector. -/
lemma IsInvBottcher.angle_of_opposite (h : IsInvBottcher c ψ) (hab : a < b) (hba : b < a + 1)
    (h₁ : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 p)) (h₂ : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 p)) {φ s : ℝ} (hs : 0 < s)
    (ho : PtSide ψ b (a + 1) p (extRay ψ φ s)) (m : ℤ) : φ < a + m ∨ b + m < φ := by
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  have e : extRay ψ φ s = extRay ψ (φ - m) s := by
    rw [← extRay_add_int ψ (φ - m) m s, sub_add_cancel]
  rw [e] at ho
  have hΓ := PtSide.not_mem ho
  rw [rayGraph_opposite] at hΓ
  have h1 : a ≠ φ - m := fun e => hΓ (Or.inr ⟨s, hs, Or.inl (by rw [e])⟩)
  have h2 : φ - m ≠ b := fun e => hΓ (Or.inr ⟨s, hs, Or.inr (by rw [e])⟩)
  exact h.not_ptSide_opposite hab hba h₁ h₂ (h.ptSide_extRay hba h₁ (lt_of_le_of_ne (by linarith [hcon.1]) h1)
    (lt_of_le_of_ne (by linarith [hcon.2]) h2) hs) ho

/-- **The complement of the inner side in a larger opposite side.** Let the pair `(a', b')` be larger than `(a, b)`, with a
different landing point. A point of `K_c` that is not on the side `(a', b')` is on the opposite side of `(a, b)`. -/
lemma IsInvBottcher.opposite_of_not_side (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {a' b' : ℝ} {p' : ℂ}
    (haa : a' < a) (hab : a < b) (hbb : b < b') (hba' : b' < a' + 1)
    (h₁ : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 p)) (h₂ : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 p))
    (h₁' : Tendsto (extRay ψ a') (𝓝[>] 0) (𝓝 p')) (h₂' : Tendsto (extRay ψ b') (𝓝[>] 0) (𝓝 p')) (hne : p' ≠ p)
    (hxK : x ∈ K c) (hx : ¬ PtSide ψ a' b' p' x) : PtSide ψ b (a + 1) p x := by
  by_cases hΓ : x ∈ rayGraph ψ a' b' p'
  · have hxp : x = p' := by
      rcases hΓ with e | ⟨s, hs, e | e⟩
      · exact e
      · exact (h.extRay_not_mem _ hs (e ▸ hxK)).elim
      · exact (h.extRay_not_mem _ hs (e ▸ hxK)).elim
    rw [hxp]
    exact h.ptSide_of_landing (by linarith) h₂ hbb (by linarith) h₂' hne
  · have := (h.ptSide_or_opposite (by linarith) hba' h₁' h₂' hΓ).resolve_left hx
    exact PtSide.mono h hc hbb (by linarith) (by linarith) h₂' (tendsto_extRay_add_one h₁') (tendsto_extRay_add_one h₁)
      this

/-- If `f(x)` is on the image of the side `(a, b)`, one of `x`, `-x` is on this side. -/
lemma PtSide.or_neg_of_fc (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (hab : a < b) (hba : b < a + 1 / 2)
    (h₁ : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 p)) (h₂ : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 p))
    (hx : PtSide ψ (2 * a) (2 * b) (fc c p) (fc c x)) : PtSide ψ a b p x ∨ PtSide ψ (a + 1 / 2) (b + 1 / 2) (-p) x := by
  obtain ⟨x', hx', e⟩ : fc c x ∈ fc c '' {q | PtSide ψ a b p q} := by
    rw [image_fc_ptSide h hc hab hba h₁ h₂]; exact hx
  rcases fc_eq_fc_iff.1 e with rfl | rfl
  · exact Or.inl hx'
  · right
    have := PtSide.neg h hc hx'
    rwa [neg_neg] at this

end Pair

/-! ## Connectedness from the rays -/

/-- Let `Γ` be closed, with countably many points in `K_c`, and `U` a union of components of its complement, `α ∈ U`. If every
ray that meets `U` is, modulo `1`, in a sector of rays in `U` that contains a ray landing at `α`, then `U` is connected. -/
theorem isPreconnected_of_rays (h : IsInvBottcher c ψ) {Γ U F : Set ℂ} (hcl : IsClosed Γ) (hF : F.Countable)
    (hΓK : Γ ∩ K c ⊆ F) (hUΓ : U ⊆ Γᶜ) (hsat : ∀ x ∈ U, ∀ y, JoinedOff Γ x y → y ∈ U) (hα : α ∈ U)
    (hray : ∀ φ s, 0 < s → extRay ψ φ s ∈ U → ∃ (a b φ₀ φ' : ℝ), extRay ψ φ s = extRay ψ φ' s ∧ a < φ' ∧ φ' < b ∧
      a < φ₀ ∧ φ₀ < b ∧ Tendsto (extRay ψ φ₀) (𝓝[>] 0) (𝓝 α) ∧ ∀ ξ t, a < ξ → ξ < b → 0 < t → extRay ψ ξ t ∈ U) :
    IsPreconnected U := by
  have hUeq : U = connectedComponentIn Γᶜ α := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨y, hyK, q, hq0, hq1, hq⟩ := exists_joinedOff_not_mem_of_countable hcl (filled_julia_set_compact c) hF hΓK
        (hUΓ hx)
      have hyU : y ∈ U := hsat x hx y ⟨q, hq0, hq1, hq⟩
      suffices hyC : y ∈ connectedComponentIn Γᶜ α by
        have hr : range q ⊆ connectedComponentIn Γᶜ α := by
          rw [connectedComponentIn_eq hyC]
          exact (isPreconnected_range q.continuous).subset_connectedComponentIn ⟨1, hq1⟩
            (by rintro _ ⟨t, rfl⟩; exact hq t)
        exact hr ⟨0, hq0⟩
      obtain ⟨φ, s, hs, rfl⟩ := exists_extRay_of_not_mem_K h hyK
      obtain ⟨a, b, φ₀, φ', e, h1, h2, h3, h4, hl, hin⟩ := hray φ s hs hyU
      rw [e]
      set E : Set ℂ := (fun p : ℝ × ℝ => extRay ψ p.1 p.2) '' (Ioo a b ×ˢ Ioi 0) with hE
      have hEc : IsPreconnected E := ((convex_Ioo a b).prod (convex_Ioi 0)).isPreconnected.image _
        (h.toExt.continuousOn_extRay2.mono fun p hp => hp.2)
      have hzE : α ∈ closure E := by
        refine mem_closure_of_tendsto hl ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact ⟨(φ₀, t), ⟨⟨h3, h4⟩, ht⟩, rfl⟩
      have hEz : IsPreconnected (insert α E) :=
        hEc.subset_closure (subset_insert _ _) (insert_subset hzE subset_closure)
      refine hEz.subset_connectedComponentIn (mem_insert _ _) ?_
        (mem_insert_of_mem _ ⟨(φ', s), ⟨⟨h1, h2⟩, hs⟩, rfl⟩)
      refine insert_subset (hUΓ hα) ?_
      rintro _ ⟨⟨ξ, t⟩, ⟨⟨h1, h2⟩, ht⟩, rfl⟩
      exact hUΓ (hin ξ t h1 h2 ht)
    · intro x hx
      have hCo : IsOpen (connectedComponentIn Γᶜ α) := hcl.isOpen_compl.connectedComponentIn
      obtain ⟨γ, hγ⟩ := ((hCo.isConnected_iff_isPathConnected).1
        ⟨⟨x, hx⟩, isPreconnected_connectedComponentIn⟩).joinedIn α (mem_connectedComponentIn (hUΓ hα)) x hx
      exact hsat α hα x ⟨γ.toContinuousMap, γ.source, γ.target, fun t => connectedComponentIn_subset _ _ (hγ t)⟩
  rw [hUeq]
  exact isPreconnected_connectedComponentIn

/-! ## The three families of pairs -/

/-- The width `e_k = 1/(56 · 8^k)`. -/
def starE (k : ℕ) : ℝ := 1 / (56 * 8 ^ k)

lemma starE_zero : starE 0 = 1 / 56 := by unfold starE; norm_num

lemma starE_succ (k : ℕ) : starE (k + 1) = starE k / 8 := by unfold starE; rw [pow_succ]; field_simp

lemma starE_pos (k : ℕ) : 0 < starE k := by unfold starE; positivity

lemma starE_le (k : ℕ) : starE k ≤ 1 / 56 := by
  induction k with
  | zero => rw [starE_zero]
  | succ k ih => rw [starE_succ]; linarith [starE_pos k]

/-- The data of the star: the pairs `A_k`, `B_k`, `C_k` land at `u_k`, `v_k`, `w_k`, the rays `1/7`, `2/7`, `4/7` at the fixed
point `α ≠ 0`. -/
structure StarData (c : ℂ) (ψ : ℂ → ℂ) (u v w : ℕ → ℂ) (α : ℂ) : Prop where
  inv : IsInvBottcher c ψ
  mem : c ∈ MandelbrotSet
  a₁ : ∀ k, Tendsto (extRay ψ (4 / 7 + 4 * starE k)) (𝓝[>] 0) (𝓝 (u k))
  a₂ : ∀ k, Tendsto (extRay ψ (8 / 7 - 4 * starE k)) (𝓝[>] 0) (𝓝 (u k))
  b₁ : ∀ k, Tendsto (extRay ψ (2 / 7 + 2 * starE k)) (𝓝[>] 0) (𝓝 (v k))
  b₂ : ∀ k, Tendsto (extRay ψ (4 / 7 - 2 * starE k)) (𝓝[>] 0) (𝓝 (v k))
  c₁ : ∀ k, Tendsto (extRay ψ (1 / 7 + starE k)) (𝓝[>] 0) (𝓝 (w k))
  c₂ : ∀ k, Tendsto (extRay ψ (2 / 7 - starE k)) (𝓝[>] 0) (𝓝 (w k))
  l₁ : Tendsto (extRay ψ (1 / 7)) (𝓝[>] 0) (𝓝 α)
  l₂ : Tendsto (extRay ψ (2 / 7)) (𝓝[>] 0) (𝓝 α)
  l₄ : Tendsto (extRay ψ (4 / 7)) (𝓝[>] 0) (𝓝 α)
  fix : fc c α = α
  ne_zero : α ≠ 0

/-- The inner side of `A_k`. -/
def InA (ψ : ℂ → ℂ) (u : ℕ → ℂ) (k : ℕ) (x : ℂ) : Prop := PtSide ψ (4 / 7 + 4 * starE k) (8 / 7 - 4 * starE k) (u k) x
/-- The inner side of `B_k`. -/
def InB (ψ : ℂ → ℂ) (v : ℕ → ℂ) (k : ℕ) (x : ℂ) : Prop := PtSide ψ (2 / 7 + 2 * starE k) (4 / 7 - 2 * starE k) (v k) x
/-- The inner side of `C_k`. -/
def InC (ψ : ℂ → ℂ) (w : ℕ → ℂ) (k : ℕ) (x : ℂ) : Prop := PtSide ψ (1 / 7 + starE k) (2 / 7 - starE k) (w k) x
/-- The outer side of `A_k`. -/
def OutA (ψ : ℂ → ℂ) (u : ℕ → ℂ) (k : ℕ) (x : ℂ) : Prop :=
  PtSide ψ (8 / 7 - 4 * starE k) (4 / 7 + 4 * starE k + 1) (u k) x
/-- The outer side of `B_k`. -/
def OutB (ψ : ℂ → ℂ) (v : ℕ → ℂ) (k : ℕ) (x : ℂ) : Prop :=
  PtSide ψ (4 / 7 - 2 * starE k) (2 / 7 + 2 * starE k + 1) (v k) x
/-- The outer side of `C_k`. -/
def OutC (ψ : ℂ → ℂ) (w : ℕ → ℂ) (k : ℕ) (x : ℂ) : Prop :=
  PtSide ψ (2 / 7 - starE k) (1 / 7 + starE k + 1) (w k) x

namespace StarData

variable {u v w : ℕ → ℂ}

/-! ### The landing points -/

lemma fc_w (D : StarData c ψ u v w α) (k : ℕ) : fc c (w k) = v k := by
  have h := D.inv.tendsto_extRay_double (D.c₁ k)
  rw [show 2 * (1 / 7 + starE k) = 2 / 7 + 2 * starE k by ring] at h
  exact tendsto_nhds_unique h (D.b₁ k)

lemma fc_v (D : StarData c ψ u v w α) (k : ℕ) : fc c (v k) = u k := by
  have h := D.inv.tendsto_extRay_double (D.b₁ k)
  rw [show 2 * (2 / 7 + 2 * starE k) = 4 / 7 + 4 * starE k by ring] at h
  exact tendsto_nhds_unique h (D.a₁ k)

lemma fc_u (D : StarData c ψ u v w α) (k : ℕ) : fc c (u (k + 1)) = w k := by
  have h := D.inv.tendsto_extRay_double (D.a₁ (k + 1))
  rw [show 2 * (4 / 7 + 4 * starE (k + 1)) = 1 / 7 + starE k + ((1 : ℤ) : ℝ) by
    rw [starE_succ]; push_cast; ring] at h
  exact tendsto_nhds_unique h (tendsto_extRay_add_int 1 (D.c₁ k))

lemma u_zero (D : StarData c ψ u v w α) : u 0 = -α := by
  have h := D.inv.tendsto_extRay_add_half D.mem D.l₁
  rw [show (1 / 7 + 1 / 2 : ℝ) = 4 / 7 + 4 * starE 0 by rw [starE_zero]; norm_num] at h
  exact tendsto_nhds_unique (D.a₁ 0) h

lemma iterate_u (D : StarData c ψ u v w α) (k : ℕ) : ((fc c)^[3])^[k] (u k) = u 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    show ((fc c)^[3])^[k] (fc c (fc c (fc c (u (k + 1))))) = u 0
    rw [D.fc_u, D.fc_w, D.fc_v, ih]

lemma u_zero_ne (D : StarData c ψ u v w α) : u 0 ≠ α := fun e => by
  rw [D.u_zero] at e
  exact D.ne_zero (self_eq_neg.1 e.symm)

lemma u_ne (D : StarData c ψ u v w α) (k : ℕ) : u k ≠ α := by
  intro e
  have h := D.iterate_u k
  have h3 : (fc c)^[3] α = α := Function.iterate_fixed D.fix 3
  rw [e, Function.iterate_fixed h3] at h
  exact D.u_zero_ne h.symm

lemma v_ne (D : StarData c ψ u v w α) (k : ℕ) : v k ≠ α := fun e =>
  D.u_ne k (by rw [← D.fc_v, e, D.fix])

lemma w_ne (D : StarData c ψ u v w α) (k : ℕ) : w k ≠ α := fun e =>
  D.v_ne k (by rw [← D.fc_w, e, D.fix])

lemma u_succ_ne (D : StarData c ψ u v w α) (k : ℕ) : u (k + 1) ≠ u k := by
  intro e
  have h3 : (fc c)^[3] (u k) = u k := by
    show fc c (fc c (fc c (u k))) = u k
    conv_lhs => rw [← e, D.fc_u, D.fc_w, D.fc_v]
  have h := D.iterate_u k
  rw [Function.iterate_fixed h3] at h
  rw [h, D.u_zero] at h3
  have h4 : (fc c)^[3] (-α) = α := by
    show fc c (fc c (fc c (-α))) = α
    rw [fc_neg, D.fix, D.fix, D.fix]
  exact D.ne_zero (self_eq_neg.1 (h4.symm.trans h3))

lemma v_succ_ne (D : StarData c ψ u v w α) (k : ℕ) : v (k + 1) ≠ v k := fun e =>
  D.u_succ_ne k (by rw [← D.fc_v, ← D.fc_v, e])

lemma w_succ_ne (D : StarData c ψ u v w α) (k : ℕ) : w (k + 1) ≠ w k := fun e =>
  D.v_succ_ne k (by rw [← D.fc_w, ← D.fc_w, e])

/-! ### The sides -/

lemma outA_of (D : StarData c ψ u v w α) {k : ℕ} (hxK : x ∈ K c) (hx : ¬ InA ψ u (k + 1) x) : OutA ψ u k x := by
  have h0 := starE_pos k
  have h1 := starE_le k
  have h2 := starE_succ k
  exact D.inv.opposite_of_not_side D.mem (by linarith) (by linarith) (by linarith) (by linarith) (D.a₁ k) (D.a₂ k)
    (D.a₁ (k + 1)) (D.a₂ (k + 1)) (D.u_succ_ne k) hxK hx

lemma outB_of (D : StarData c ψ u v w α) {k : ℕ} (hxK : x ∈ K c) (hx : ¬ InB ψ v (k + 1) x) : OutB ψ v k x := by
  have h0 := starE_pos k
  have h1 := starE_le k
  have h2 := starE_succ k
  exact D.inv.opposite_of_not_side D.mem (by linarith) (by linarith) (by linarith) (by linarith) (D.b₁ k) (D.b₂ k)
    (D.b₁ (k + 1)) (D.b₂ (k + 1)) (D.v_succ_ne k) hxK hx

lemma outC_of (D : StarData c ψ u v w α) {k : ℕ} (hxK : x ∈ K c) (hx : ¬ InC ψ w (k + 1) x) : OutC ψ w k x := by
  have h0 := starE_pos k
  have h1 := starE_le k
  have h2 := starE_succ k
  exact D.inv.opposite_of_not_side D.mem (by linarith) (by linarith) (by linarith) (by linarith) (D.c₁ k) (D.c₂ k)
    (D.c₁ (k + 1)) (D.c₂ (k + 1)) (D.w_succ_ne k) hxK hx

lemma not_bothA (D : StarData c ψ u v w α) {k : ℕ} (hi : InA ψ u k x) (ho : OutA ψ u k x) : False := by
  have h0 := starE_pos k
  have h1 := starE_le k
  exact D.inv.not_ptSide_opposite (by linarith) (by linarith) (D.a₁ k) (D.a₂ k) hi ho

lemma not_bothB (D : StarData c ψ u v w α) {k : ℕ} (hi : InB ψ v k x) (ho : OutB ψ v k x) : False := by
  have h0 := starE_pos k
  have h1 := starE_le k
  exact D.inv.not_ptSide_opposite (by linarith) (by linarith) (D.b₁ k) (D.b₂ k) hi ho

lemma not_bothC (D : StarData c ψ u v w α) {k : ℕ} (hi : InC ψ w k x) (ho : OutC ψ w k x) : False := by
  have h0 := starE_pos k
  have h1 := starE_le k
  exact D.inv.not_ptSide_opposite (by linarith) (by linarith) (D.c₁ k) (D.c₂ k) hi ho

/-- **`f` maps the outer side of `A_{k+1}` onto the outer side of `C_k`.** -/
lemma image_outA (D : StarData c ψ u v w α) (k : ℕ) : fc c '' {x | OutA ψ u (k + 1) x} = {x | OutC ψ w k x} := by
  have h0 := starE_pos k
  have h1 := starE_le k
  have h2 := starE_succ k
  have h := image_fc_ptSide D.inv D.mem (a := 8 / 7 - 4 * starE (k + 1)) (b := 4 / 7 + 4 * starE (k + 1) + 1)
    (by linarith) (by linarith) (D.a₂ (k + 1)) (tendsto_extRay_add_one (D.a₁ (k + 1)))
  rw [D.fc_u] at h
  unfold OutA OutC
  rw [h]
  ext y
  have e1 : 2 * (8 / 7 - 4 * starE (k + 1)) = 2 / 7 - starE k + ((2 : ℤ) : ℝ) := by rw [h2]; push_cast; ring
  have e2 : 2 * (4 / 7 + 4 * starE (k + 1) + 1) = 1 / 7 + starE k + 1 + ((2 : ℤ) : ℝ) := by rw [h2]; push_cast; ring
  rw [e1, e2]
  constructor
  · intro hy
    have := PtSide.add_int hy (-2)
    rwa [show 2 / 7 - starE k + ((2 : ℤ) : ℝ) + ((-2 : ℤ) : ℝ) = 2 / 7 - starE k by push_cast; ring,
      show 1 / 7 + starE k + 1 + ((2 : ℤ) : ℝ) + ((-2 : ℤ) : ℝ) = 1 / 7 + starE k + 1 by push_cast; ring] at this
  · exact fun hy => PtSide.add_int hy 2

lemma outC_fc (D : StarData c ψ u v w α) {k : ℕ} (hx : OutA ψ u (k + 1) x) : OutC ψ w k (fc c x) := by
  have : fc c x ∈ {x | OutC ψ w k x} := D.image_outA k ▸ mem_image_of_mem (fc c) hx
  exact this

/-- The points of `K_c` that are not inside any pair. -/
def Outer (c : ℂ) (ψ : ℂ → ℂ) (u v w : ℕ → ℂ) (x : ℂ) : Prop :=
  x ∈ K c ∧ ∀ k, ¬ InA ψ u k x ∧ ¬ InB ψ v k x ∧ ¬ InC ψ w k x

/-- **The set of these points is invariant under `f`.** -/
lemma outer_fc (D : StarData c ψ u v w α) (hx : Outer c ψ u v w x) : Outer c ψ u v w (fc c x) := by
  obtain ⟨hxK, hx⟩ := hx
  refine ⟨fc_mem_K_iff.2 hxK, fun k => ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩⟩
  · have h0 := starE_pos k
    have h1 := starE_le k
    have hz := starE_zero
    rcases PtSide.or_neg_of_fc D.inv D.mem (a := 2 / 7 + 2 * starE k) (b := 4 / 7 - 2 * starE k) (by linarith)
      (by linarith) (D.b₁ k) (D.b₂ k) (x := x) (by
        rw [D.fc_v, show 2 * (2 / 7 + 2 * starE k) = 4 / 7 + 4 * starE k by ring,
          show 2 * (4 / 7 - 2 * starE k) = 8 / 7 - 4 * starE k by ring]
        exact hi) with h | h
    · exact (hx k).2.1 h
    · exact (hx 0).1 (PtSide.mono D.inv D.mem (by linarith) (by linarith) (by linarith)
        (D.inv.tendsto_extRay_add_half D.mem (D.b₁ k)) (D.inv.tendsto_extRay_add_half D.mem (D.b₂ k)) (D.a₂ 0) h)
  · have h0 := starE_pos k
    have h1 := starE_le k
    have hz := starE_zero
    rcases PtSide.or_neg_of_fc D.inv D.mem (a := 1 / 7 + starE k) (b := 2 / 7 - starE k) (by linarith)
      (by linarith) (D.c₁ k) (D.c₂ k) (x := x) (by
        rw [D.fc_w, show 2 * (1 / 7 + starE k) = 2 / 7 + 2 * starE k by ring,
          show 2 * (2 / 7 - starE k) = 4 / 7 - 2 * starE k by ring]
        exact hi) with h | h
    · exact (hx k).2.2 h
    · exact (hx 0).1 (PtSide.mono D.inv D.mem (by linarith) (by linarith) (by linarith)
        (D.inv.tendsto_extRay_add_half D.mem (D.c₁ k)) (D.inv.tendsto_extRay_add_half D.mem (D.c₂ k)) (D.a₂ 0) h)
  · exact D.not_bothC hi (D.outC_fc (D.outA_of hxK (hx (k + 2)).1))

lemma alpha_outA (D : StarData c ψ u v w α) (k : ℕ) : OutA ψ u k α := by
  have h0 := starE_pos k
  exact D.inv.ptSide_of_landing (by linarith [starE_le k]) (D.a₂ k) (φ := 1 / 7 + 1) (by linarith) (by linarith)
    (tendsto_extRay_add_one D.l₁) (D.u_ne k).symm

lemma alpha_outB (D : StarData c ψ u v w α) (k : ℕ) : OutB ψ v k α := by
  have h0 := starE_pos k
  exact D.inv.ptSide_of_landing (by linarith [starE_le k]) (D.b₂ k) (φ := 4 / 7) (by linarith) (by linarith)
    D.l₄ (D.v_ne k).symm

lemma alpha_outC (D : StarData c ψ u v w α) (k : ℕ) : OutC ψ w k α := by
  have h0 := starE_pos k
  exact D.inv.ptSide_of_landing (by linarith [starE_le k]) (D.c₂ k) (φ := 2 / 7) (by linarith) (by linarith)
    D.l₂ (D.w_ne k).symm

lemma isOpen_outA (D : StarData c ψ u v w α) (k : ℕ) : IsOpen {x | OutA ψ u k x} := by
  have h0 := starE_pos k
  have h1 := starE_le k
  exact D.inv.isOpen_ptSide (by linarith) (by linarith) (D.a₂ k) (tendsto_extRay_add_one (D.a₁ k))

lemma isOpen_outB (D : StarData c ψ u v w α) (k : ℕ) : IsOpen {x | OutB ψ v k x} := by
  have h0 := starE_pos k
  have h1 := starE_le k
  exact D.inv.isOpen_ptSide (by linarith) (by linarith) (D.b₂ k) (tendsto_extRay_add_one (D.b₁ k))

lemma isOpen_outC (D : StarData c ψ u v w α) (k : ℕ) : IsOpen {x | OutC ψ w k x} := by
  have h0 := starE_pos k
  have h1 := starE_le k
  exact D.inv.isOpen_ptSide (by linarith) (by linarith) (D.c₂ k) (tendsto_extRay_add_one (D.c₁ k))

lemma isOpen_in (D : StarData c ψ u v w α) (k : ℕ) :
    IsOpen {x | InA ψ u k x} ∧ IsOpen {x | InB ψ v k x} ∧ IsOpen {x | InC ψ w k x} := by
  have h0 := starE_pos k
  have h1 := starE_le k
  exact ⟨D.inv.isOpen_ptSide (by linarith) (by linarith) (D.a₁ k) (D.a₂ k),
    D.inv.isOpen_ptSide (by linarith) (by linarith) (D.b₁ k) (D.b₂ k),
    D.inv.isOpen_ptSide (by linarith) (by linarith) (D.c₁ k) (D.c₂ k)⟩

/-- **The domain `U` around `α` is connected.** -/
theorem isPreconnected_star (D : StarData c ψ u v w α) :
    IsPreconnected {x | OutA ψ u 0 x ∧ OutB ψ v 0 x ∧ OutC ψ w 0 x} := by
  have hz := starE_zero
  set ΓA := rayGraph ψ (8 / 7 - 4 * starE 0) (4 / 7 + 4 * starE 0 + 1) (u 0) with hΓA
  set ΓB := rayGraph ψ (4 / 7 - 2 * starE 0) (2 / 7 + 2 * starE 0 + 1) (v 0) with hΓB
  set ΓC := rayGraph ψ (2 / 7 - starE 0) (1 / 7 + starE 0 + 1) (w 0) with hΓC
  have hK : ∀ {a b : ℝ} {p y : ℂ}, y ∈ rayGraph ψ a b p → y ∈ K c → y = p := by
    rintro a b p y (e | ⟨s, hs, e | e⟩) hyK
    · exact e
    · exact (D.inv.extRay_not_mem _ hs (e ▸ hyK)).elim
    · exact (D.inv.extRay_not_mem _ hs (e ▸ hyK)).elim
  refine isPreconnected_of_rays (α := α) D.inv (Γ := ΓA ∪ (ΓB ∪ ΓC)) (F := {u 0, v 0, w 0})
    ((D.inv.toExt.isClosed_rayGraph (D.a₂ 0) (tendsto_extRay_add_one (D.a₁ 0))).union
      ((D.inv.toExt.isClosed_rayGraph (D.b₂ 0) (tendsto_extRay_add_one (D.b₁ 0))).union
        (D.inv.toExt.isClosed_rayGraph (D.c₂ 0) (tendsto_extRay_add_one (D.c₁ 0)))))
    (Set.toFinite _).countable ?_ ?_ ?_ ⟨D.alpha_outA 0, D.alpha_outB 0, D.alpha_outC 0⟩ ?_
  · rintro y ⟨h | h | h, hyK⟩
    · exact Or.inl (hK h hyK)
    · exact Or.inr (Or.inl (hK h hyK))
    · exact Or.inr (Or.inr (hK h hyK))
  · rintro x ⟨h1, h2, h3⟩ (h | h | h)
    · exact PtSide.not_mem h1 h
    · exact PtSide.not_mem h2 h
    · exact PtSide.not_mem h3 h
  · rintro x ⟨h1, h2, h3⟩ y ⟨q, hq0, hq1, hq⟩
    exact ⟨PtSide.of_joinedOff (JoinedOff.symm ⟨q, hq0, hq1, fun t ht => hq t (Or.inl ht)⟩) h1,
      PtSide.of_joinedOff (JoinedOff.symm ⟨q, hq0, hq1, fun t ht => hq t (Or.inr (Or.inl ht))⟩) h2,
      PtSide.of_joinedOff (JoinedOff.symm ⟨q, hq0, hq1, fun t ht => hq t (Or.inr (Or.inr ht))⟩) h3⟩
  · intro φ s hs hU
    -- reduce the angle to `[15/14, 29/14)`
    set m : ℤ := ⌊φ - 15 / 14⌋ with hm
    obtain ⟨φ', hφ'⟩ : ∃ φ' : ℝ, φ' = φ - m := ⟨_, rfl⟩
    have h1 : 15 / 14 ≤ φ' := by have := Int.floor_le (φ - 15 / 14); rw [hφ']; linarith
    have h2 : φ' < 29 / 14 := by have := Int.lt_floor_add_one (φ - 15 / 14); rw [hφ']; linarith
    have hrep : extRay ψ φ s = extRay ψ φ' s := by
      rw [← extRay_add_int ψ φ' m s]; congr 1; rw [hφ']; ring
    rw [hrep] at hU ⊢
    obtain ⟨hA, hB, hC⟩ := hU
    have a0 := D.inv.angle_of_opposite (by linarith) (by linarith) (D.a₁ 0) (D.a₂ 0) hs hA 0
    have a1 := D.inv.angle_of_opposite (by linarith) (by linarith) (D.a₁ 0) (D.a₂ 0) hs hA 1
    have b1 := D.inv.angle_of_opposite (by linarith) (by linarith) (D.b₁ 0) (D.b₂ 0) hs hB 1
    have c1 := D.inv.angle_of_opposite (by linarith) (by linarith) (D.c₁ 0) (D.c₂ 0) hs hC 1
    push_cast at a0 a1 b1 c1
    replace a0 := a0.resolve_left (by linarith)
    replace a1 := a1.resolve_right (by linarith)
    have hin : ∀ mb mc : ℤ, ∀ ξ t : ℝ, 0 < t → 15 / 14 < ξ → ξ < 23 / 14 → 15 / 28 + mb < ξ → ξ < 37 / 28 + mb →
        15 / 56 + mc < ξ → ξ < 65 / 56 + mc →
        extRay ψ ξ t ∈ {x | OutA ψ u 0 x ∧ OutB ψ v 0 x ∧ OutC ψ w 0 x} := by
      intro mb mc ξ t ht h1 h2 h3 h4 h5 h6
      exact ⟨D.inv.opposite_extRay (by linarith) (D.a₂ 0) 0 (by push_cast; linarith) (by push_cast; linarith) ht,
        D.inv.opposite_extRay (by linarith) (D.b₂ 0) mb (by linarith) (by linarith) ht,
        D.inv.opposite_extRay (by linarith) (D.c₂ 0) mc (by linarith) (by linarith) ht⟩
    rcases c1 with c1 | c1
    · refine ⟨15 / 14, 65 / 56, 1 / 7 + 1, φ', rfl, by linarith, by linarith, by norm_num, by norm_num,
        tendsto_extRay_add_one D.l₁, fun ξ t h1 h2 ht => hin 0 0 ξ t ht ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> push_cast <;> linarith
    rcases b1 with b1 | b1
    · refine ⟨71 / 56, 37 / 28, 2 / 7 + 1, φ', rfl, by linarith, by linarith, by norm_num, by norm_num,
        tendsto_extRay_add_one D.l₂, fun ξ t h1 h2 ht => hin 0 1 ξ t ht ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> push_cast <;> linarith
    · refine ⟨43 / 28, 23 / 14, 4 / 7 + 1, φ', rfl, by linarith, by linarith, by norm_num, by norm_num,
        tendsto_extRay_add_one D.l₄, fun ξ t h1 h2 ht => hin 1 1 ξ t ht ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> push_cast <;> linarith

/-- The domain `S = {x ∈ Out A_1 | f(x) ∈ Out A_0 ∩ Out B_0}` of the star. -/
def starS (c : ℂ) (ψ : ℂ → ℂ) (u v : ℕ → ℂ) : Set ℂ := {x | OutA ψ u (0 + 1) x ∧ OutA ψ u 0 (fc c x) ∧ OutB ψ v 0 (fc c x)}

/-- The domain `U = Out A_0 ∩ Out B_0 ∩ Out C_0` of the star. -/
def starU (ψ : ℂ → ℂ) (u v w : ℕ → ℂ) : Set ℂ := {x | OutA ψ u 0 x ∧ OutB ψ v 0 x ∧ OutC ψ w 0 x}

/-- **`f` maps `S ⊆ U` bijectively onto `U`, without critical point.** -/
theorem star_domain (D : StarData c ψ u v w α) : IsOpen (starS c ψ u v) ∧ IsOpen (starU ψ u v w) ∧ starS c ψ u v ⊆ starU ψ u v w ∧
    InjOn (fc c) (starS c ψ u v) ∧ fc c '' starS c ψ u v = starU ψ u v w ∧ ∀ y ∈ starS c ψ u v, deriv (fc c) y ≠ 0 := by
  have hz := starE_zero
  have h1 := starE_succ 0
  rw [zero_add, hz] at h1
  have hfc : Continuous (fc c) := continuous_fc c
  have hd : ∀ x, deriv (fc c) x = 2 * x := fun x => by
    have h : HasDerivAt (fun x : ℂ => x ^ 2 + c) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).add_const c
    exact h.deriv
  have hSU : starS c ψ u v ⊆ starU ψ u v w := by
    rintro y ⟨h1', h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · exact PtSide.mono D.inv D.mem (by rw [zero_add]; linarith) (by rw [zero_add]; linarith) (by linarith)
        (D.a₂ (0 + 1)) (tendsto_extRay_add_one (D.a₁ (0 + 1))) (tendsto_extRay_add_one (D.a₁ 0)) h1'
    · have e1 : 2 * (2 / 7 + 2 * starE 0) = 4 / 7 + 4 * starE 0 := by ring
      have e2 : 2 * (4 / 7 - 2 * starE 0) = 8 / 7 - 4 * starE 0 := by ring
      refine (D.inv.ptSide_or_opposite (by linarith) (by linarith) (D.b₁ 0) (D.b₂ 0) fun hΓ => ?_).resolve_left
        fun hi => ?_
      · have := fc_mem_rayGraph D.inv hΓ
        rw [e1, e2, D.fc_v, ← rayGraph_opposite] at this
        exact PtSide.not_mem h2 this
      · have := PtSide.map_fc D.inv D.mem (by linarith) (D.b₁ 0) (D.b₂ 0) hi
        rw [e1, e2, D.fc_v] at this
        exact D.not_bothA this h2
    · have e1 : 2 * (1 / 7 + starE 0) = 2 / 7 + 2 * starE 0 := by ring
      have e2 : 2 * (2 / 7 - starE 0) = 4 / 7 - 2 * starE 0 := by ring
      refine (D.inv.ptSide_or_opposite (by linarith) (by linarith) (D.c₁ 0) (D.c₂ 0) fun hΓ => ?_).resolve_left
        fun hi => ?_
      · have := fc_mem_rayGraph D.inv hΓ
        rw [e1, e2, D.fc_w, ← rayGraph_opposite] at this
        exact PtSide.not_mem h3 this
      · have := PtSide.map_fc D.inv D.mem (by linarith) (D.c₁ 0) (D.c₂ 0) hi
        rw [e1, e2, D.fc_w] at this
        exact D.not_bothB this h3
  have himg : fc c '' starS c ψ u v = starU ψ u v w := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, ⟨h1', h2, h3⟩, rfl⟩
      exact ⟨h2, h3, D.outC_fc h1'⟩
    · rintro y ⟨h1', h2, h3⟩
      obtain ⟨y', hy', rfl⟩ : y ∈ fc c '' {x | OutA ψ u (0 + 1) x} := by rw [D.image_outA]; exact h3
      exact ⟨y', ⟨hy', h1', h2⟩, rfl⟩
  have hwid : 4 / 7 + 4 * starE (0 + 1) + 1 < 8 / 7 - 4 * starE (0 + 1) + 1 / 2 := by rw [zero_add]; linarith
  refine ⟨?_, ?_, hSU, ?_, himg, ?_⟩
  · exact (D.isOpen_outA _).inter (((D.isOpen_outA 0).preimage hfc).inter ((D.isOpen_outB 0).preimage hfc))
  · exact (D.isOpen_outA 0).inter ((D.isOpen_outB 0).inter (D.isOpen_outC 0))
  · exact (injOn_fc_ptSide D.inv D.mem hwid (D.a₂ _) (tendsto_extRay_add_one (D.a₁ _))).mono fun y hy => hy.1
  · rintro y ⟨h1', -⟩ e
    rw [hd] at e
    have hy0 : y = 0 := by simpa using e
    subst hy0
    exact PtSide.not_neg_of_lt D.inv D.mem hwid (D.a₂ _) (tendsto_extRay_add_one (D.a₁ _)) h1'
      (by rw [neg_zero]; exact h1')

lemma alpha_starS (D : StarData c ψ u v w α) : α ∈ starS c ψ u v :=
  ⟨D.alpha_outA _, by rw [D.fix]; exact D.alpha_outA 0, by rw [D.fix]; exact D.alpha_outB 0⟩

/-- **Rigidity at the star.** The only point of `K_c` that is not inside any of the pairs `A_k`, `B_k`, `C_k` is the repelling
fixed point `α`. -/
theorem eq_of_star (D : StarData c ψ u v w α) (hrep : 1 < ‖2 * α‖) (hx : Outer c ψ u v w x) : x = α := by
  have horb : ∀ k, Outer c ψ u v w ((fc c)^[k] x) := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact D.outer_fc ih
  have hd : ∀ x, deriv (fc c) x = 2 * x := fun x => by
    have h : HasDerivAt (fun x : ℂ => x ^ 2 + c) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).add_const c
    exact h.deriv
  obtain ⟨hSo, hUo, hSU, hinj, himg, hcrit⟩ := D.star_domain
  refine eq_fixed_of_orbit_mem (g := green_function c) (h := fc c) (S := starS c ψ u v) (U := starU ψ u v w)
    (L := K c ∩ ({x | InA ψ u 1 x}ᶜ ∩ ({x | InB ψ v 1 x}ᶜ ∩ {x | InC ψ w 1 x}ᶜ)))
    (by unfold fc; fun_prop) hSo hUo D.isPreconnected_star hSU hinj himg hcrit (continuous_green_function c)
    (green_function_nonneg c) PuzzleBase.green_fc (fun B => ⟨_, fun x hx => norm_le_of_green_le c hx⟩)
    D.alpha_starS D.fix (by rwa [hd])
    (fun k => ?_) ?_ ?_ (fun k => ⟨(horb k).1, ((horb k).2 1).1, ((horb k).2 1).2.1, ((horb k).2 1).2.2⟩)
  · have hk := horb k
    have hk' := D.outer_fc hk
    exact ⟨D.outA_of hk.1 (hk.2 _).1, D.outA_of hk'.1 (hk'.2 _).1, D.outB_of hk'.1 (hk'.2 _).2.1⟩
  · obtain ⟨oA, oB, oC⟩ := D.isOpen_in 1
    exact (filled_julia_set_compact c).inter_right (oA.isClosed_compl.inter (oB.isClosed_compl.inter oC.isClosed_compl))
  · rintro y ⟨hyK, h1', h2, h3⟩
    exact ⟨D.outA_of hyK h1', D.outB_of hyK h2, D.outC_of hyK h3⟩

end StarData

end

end MLC.Quadratic

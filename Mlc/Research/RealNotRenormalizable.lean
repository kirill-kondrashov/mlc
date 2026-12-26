import Mlc.Research.RealCycleGraph
import Mlc.Research.CycleSeparation

/-!
# Lemma T at every real parameter that is not renormalizable and has only repelling cycles

Let `x ∈ M` be real, not renormalizable (`RealRenormalizable`, a statement on intervals of the line), with all cycles repelling. The puzzle of the rays at the
fixed point `α = -a` alone does not always suffice: the critical orbit can be trapped. **One or two more real cycles suffice**, and the choice is one-dimensional.

* `CoreData x a`: the numbers `x = -a - a²`, `1/2 < a ≤ 1`, `a < f²(0) < 1 + a`. `psiR` is the inverse branch of `f²` that fixes `-a`; its iterates tend to `-a`.
* `IsClust x y`: `y` is a limit point of the critical orbit. `CoreData.exists_clust`: there is one in `(-a, a)`.
* `CoreData.exists_cyc`: if `f^k(r) = -a`, there are periodic points `t` near `r` with `f^k(t) = ψ^m(t)`; their cycle goes to `-a` and comes back along `ψ`.
* `exists_cut_of_not_renormalizable`: for `j ≥ 1` some point between `0` and `f^j(0)` falls on `-a`. Otherwise the points that are not cut from `0` form an interval
  on which `f^i`, `i ≥ 2`, is a renormalization.
* **`nonempty_parameterRealization_of_real_not_renormalizable`**: Lemma T.
* **`nonempty_parameterRealization_of_not_realRenormalizable`**: the same without the hypothesis on the cycles; the other cases are known (interior points of `M`, and
  the parameters with an indifferent cycle).

Steps E2 to E5 of section 9 of `docs/plans/preperiodic_rays.md`; the proof on paper is in section 8 there, with the period `p = 1`. The statement is a part of the
theorem of Yoccoz; no quadratic-like map is used.
-/

open Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

variable {x a : ℝ}

/-! ## Limits of monotone orbits -/

/-- A decreasing orbit in a compact interval tends to a fixed point. -/
lemma exists_fixed_of_antitone {h : ℝ → ℝ} (hc : Continuous h) {p q t : ℝ} (hs : ∀ n, h^[n] t ∈ Icc p q) (hd : ∀ n, h^[n + 1] t ≤ h^[n] t) :
    ∃ L ∈ Icc p q, Tendsto (fun n => h^[n] t) atTop (𝓝 L) ∧ h L = L := by
  have h1 := tendsto_atTop_ciInf (antitone_nat_of_succ_le hd) ⟨p, by rintro _ ⟨n, rfl⟩; exact (hs n).1⟩
  exact ⟨_, isClosed_Icc.mem_of_tendsto h1 (Eventually.of_forall hs), h1, isFixedPt_of_tendsto_iterate h1 hc.continuousAt⟩

/-- An increasing orbit in a compact interval tends to a fixed point. -/
lemma exists_fixed_of_monotone {h : ℝ → ℝ} (hc : Continuous h) {p q t : ℝ} (hs : ∀ n, h^[n] t ∈ Icc p q) (hd : ∀ n, h^[n] t ≤ h^[n + 1] t) :
    ∃ L ∈ Icc p q, h L = L := by
  have h1 := tendsto_atTop_ciSup (monotone_nat_of_le_succ hd) ⟨q, by rintro _ ⟨n, rfl⟩; exact (hs n).2⟩
  exact ⟨_, isClosed_Icc.mem_of_tendsto h1 (Eventually.of_forall hs), isFixedPt_of_tendsto_iterate h1 hc.continuousAt⟩

lemma continuous_rq_iterate (x : ℝ) (n : ℕ) : Continuous (rq x)^[n] := (continuous_rq x).iterate n

/-! ## Renormalizable on the line -/

/-- **`x` is renormalizable on the real line**: for some `i ≥ 2` the map `f^i` sends an interval `[-b, b]` into itself and its ends to one of its ends, and the images of the open
interval under `f^0, …, f^{i-1}` are disjoint. -/
def RealRenormalizable (x : ℝ) : Prop :=
  ∃ i b, 2 ≤ i ∧ 0 < b ∧ |(rq x)^[i] b| = b ∧ MapsTo (rq x)^[i] (Icc (-b) b) (Icc (-b) b) ∧
    ∀ k l, k < l → l < i → Disjoint ((rq x)^[k] '' Ioo (-b) b) ((rq x)^[l] '' Ioo (-b) b)

lemma uIcc_subset_image {h : ℝ → ℝ} (hc : Continuous h) (s t : ℝ) : uIcc (h s) (h t) ⊆ h '' uIcc s t :=
  intermediate_value_uIcc hc.continuousOn

/-- **The cuts at every depth.** Let `x` be not renormalizable, `P` forward invariant with `-a ∈ P` for a point `a > 0` with `f(a) = -a` and `x < -a`, and let the critical orbit miss `P` and
not return to `0`. Then for every `j ≥ 1` some point between `0` and `f^j(0)` falls on `P`. -/
theorem exists_cut_of_not_renormalizable (hren : ¬ RealRenormalizable x) {P : Set ℝ} (hP : ∀ t ∈ P, rq x t ∈ P) (ha0 : 0 < a) (ha : rq x a = -a) (haP : -a ∈ P)
    (hxa : x < -a) (h0 : ∀ n, (rq x)^[n] 0 ∉ P) (hz : ∀ j, 1 ≤ j → (rq x)^[j] 0 ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ∃ s n, Btw s 0 ((rq x)^[j] 0) ∧ (rq x)^[n] s ∈ P := by
  classical
  -- the points that are not cut from `0`
  set J : Set ℝ := {t | ∀ s ∈ uIcc 0 t, ∀ n, (rq x)^[n] s ∉ P} with hJ
  have hPn : ∀ n, ∀ t ∈ P, (rq x)^[n] t ∈ P := fun n t ht => by
    induction n with
    | zero => exact ht
    | succ n ih => rw [Function.iterate_succ_apply']; exact hP _ ih
  suffices hcl : ∀ j, 1 ≤ j → (rq x)^[j] 0 ∉ J by
    have h1 := hcl j hj
    simp only [hJ, mem_ofPred_eq] at h1
    push Not at h1
    obtain ⟨s, hs, n, hn⟩ := h1
    refine ⟨s, n, ?_, hn⟩
    have e0 : s ≠ 0 := fun e => h0 n (e ▸ hn)
    have e1 : s ≠ (rq x)^[j] 0 := fun e => h0 (n + j) (by rw [Function.iterate_add_apply, ← e]; exact hn)
    rcases mem_uIcc.1 hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨lt_of_le_of_ne h2 e0.symm, lt_of_le_of_ne h3 e1⟩
    · exact Or.inr ⟨lt_of_le_of_ne h2 e1.symm, lt_of_le_of_ne h3 e0⟩
  by_contra hcon
  push Not at hcon
  -- the first return to `J`
  set i := Nat.find hcon with hi
  obtain ⟨hi1, hiJ⟩ : 1 ≤ i ∧ (rq x)^[i] 0 ∈ J := Nat.find_spec hcon
  have hmin : ∀ k, 1 ≤ k → k < i → (rq x)^[k] 0 ∉ J := fun k hk hki h => Nat.find_min hcon hki ⟨hk, h⟩
  have hJsub : ∀ {t s}, t ∈ J → s ∈ uIcc 0 t → s ∈ J := fun {t s} ht hs r hr =>
    ht r (uIcc_subset_uIcc left_mem_uIcc hs hr)
  have hJneg : ∀ {t}, t ∈ J → -t ∈ J := fun {t} ht s hs n hn => by
    have hs' : -s ∈ uIcc 0 t := by
      rcases mem_uIcc.1 hs with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    refine ht _ hs' (n + 1) ?_
    rw [Function.iterate_succ_apply, rq_neg, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hP _ hn
  have hJa : ∀ {t}, t ∈ J → -a < t ∧ t < a := fun {t} ht => by
    constructor
    · by_contra h
      exact ht (-a) (mem_uIcc.2 (Or.inr ⟨not_lt.1 h, by linarith⟩)) 0 haP
    · by_contra h
      exact ht a (mem_uIcc.2 (Or.inl ⟨ha0.le, not_lt.1 h⟩)) 1 (by rw [Function.iterate_one, ha]; exact haP)
  have hi2 : 2 ≤ i := by
    by_contra h
    have e : i = 1 := by omega
    rw [e] at hiJ
    have := (hJa hiJ).1
    simp only [Function.iterate_one, rq] at this
    linarith
  have hiJ0 := hiJ
  -- `f^i` maps `J` into `J`
  have hstep : ∀ m, 1 ≤ m → ∀ t, t ∈ J → (rq x)^[m] t ∈ J → (rq x)^[m] 0 ∈ J := fun m hm t ht h s hs n hn => by
    rcases uIcc_subset_uIcc_union_uIcc (b := (rq x)^[m] t) hs with h1 | h1
    · exact h s h1 n hn
    · rw [uIcc_comm] at h1
      obtain ⟨r, hr, rfl⟩ := uIcc_subset_image (continuous_rq_iterate x m) 0 t h1
      exact ht r hr (n + m) (by rw [Function.iterate_add_apply]; exact hn)
  have hmaps : ∀ t ∈ J, (rq x)^[i] t ∈ J := fun t ht s hs n hn => by
    rcases uIcc_subset_uIcc_union_uIcc (b := (rq x)^[i] 0) hs with h1 | h1
    · exact hiJ0 s h1 n hn
    · obtain ⟨r, hr, rfl⟩ := uIcc_subset_image (continuous_rq_iterate x i) 0 t h1
      exact ht r hr (n + i) (by rw [Function.iterate_add_apply]; exact hn)
  -- the end of `J`
  have hbd : BddAbove J := ⟨a, fun t ht => (hJa ht).2.le⟩
  set b := sSup J with hb
  have habs : |(rq x)^[i] 0| ∈ J := by
    rcases abs_choice ((rq x)^[i] 0) with e | e <;> rw [e]
    · exact hiJ0
    · exact hJneg hiJ0
  have hb0 : 0 < b := (abs_pos.2 (hz i hi1)).trans_le (le_csSup hbd habs)
  have hle : ∀ t ∈ J, t ∈ Icc (-b) b := fun t ht => ⟨by linarith [le_csSup hbd (hJneg ht)], le_csSup hbd ht⟩
  have hIoo : Ioo (-b) b ⊆ J := by
    have hpos : ∀ t, 0 ≤ t → t < b → t ∈ J := fun t h1 h2 => by
      obtain ⟨u, hu, hu'⟩ := exists_lt_of_lt_csSup ⟨_, habs⟩ h2
      exact hJsub hu (mem_uIcc.2 (Or.inl ⟨h1, hu'.le⟩))
    rintro t ⟨h1, h2⟩
    rcases le_total 0 t with h3 | h3
    · exact hpos t h3 h2
    · have := hJneg (hpos (-t) (by linarith) (by linarith))
      rwa [neg_neg] at this
  have hIcc : MapsTo (rq x)^[i] (Icc (-b) b) (Icc (-b) b) := by
    have h1 : MapsTo (rq x)^[i] (Ioo (-b) b) (Icc (-b) b) := fun t ht => hle _ (hmaps t (hIoo ht))
    have h2 := h1.closure (continuous_rq_iterate x i)
    rwa [closure_Ioo (by linarith), isClosed_Icc.closure_eq] at h2
  refine hren ⟨i, b, hi2, hb0, ?_, hIcc, fun k l hkl hli => ?_⟩
  · -- the end goes to an end
    refine le_antisymm (abs_le.2 (hIcc ⟨by linarith, le_rfl⟩)) ?_
    by_contra hlt
    have h1 : (rq x)^[i] b ∈ Ioo (-b) b := abs_lt.1 (not_le.1 hlt)
    obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds ((continuous_rq_iterate x i).continuousAt.preimage_mem_nhds (Ioo_mem_nhds h1.1 h1.2)) (exists_gt b)
    have h2 : (b + u) / 2 ∈ J := fun s hs n hn => by
      rw [uIcc_of_le (by linarith)] at hs
      rcases lt_or_ge s b with h3 | h3
      · exact hIoo ⟨by linarith [hs.1], h3⟩ s right_mem_uIcc n hn
      · refine hIoo (hsub ⟨h3, by linarith [hs.2]⟩) _ right_mem_uIcc n ?_
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
        exact hPn i _ hn
    linarith [le_csSup hbd h2]
  · -- the images are disjoint
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    refine hmin (i - l + k) (by omega) (by omega) (hstep _ (by omega) u (hIoo hu) ?_)
    rw [Function.iterate_add_apply, ← e, ← Function.iterate_add_apply, Nat.sub_add_cancel hli.le]
    exact hmaps v (hIoo hv)

/-! ## The core -/

/-- The fixed point `-a` and the first points of the critical orbit. -/
structure CoreData (x a : ℝ) : Prop where
  eq : x = -a - a ^ 2
  half : 1 / 2 < a
  one : a ≤ 1
  two : a < rq x x
  beta : rq x x < 1 + a

/-- The inverse branch of `f²` that fixes `-a`. -/
def psiR (x t : ℝ) : ℝ := -Real.sqrt (-x - Real.sqrt (t - x))

lemma continuous_psiR (x : ℝ) : Continuous (psiR x) := by unfold psiR; fun_prop

lemma psiR_nonpos (x t : ℝ) : psiR x t ≤ 0 := neg_nonpos.2 (Real.sqrt_nonneg _)

/-- `y` is a limit point of the critical orbit. -/
def IsClust (x y : ℝ) : Prop := ∀ s ∈ 𝓝 y, ∃ᶠ n in atTop, (rq x)^[n] 0 ∈ s

lemma IsClust.map {y : ℝ} (h : IsClust x y) : IsClust x (rq x y) := fun s hs => by
  have h1 := h _ ((continuous_rq x).continuousAt.preimage_mem_nhds hs)
  rw [frequently_atTop] at h1 ⊢
  intro X
  obtain ⟨n, hn, h2⟩ := h1 X
  exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply']; exact h2⟩

lemma IsClust.iterate {y : ℝ} (h : IsClust x y) (n : ℕ) : IsClust x ((rq x)^[n] y) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.map

lemma exists_clust_of_frequently {p q : ℝ} (h : ∃ᶠ n in atTop, (rq x)^[n] 0 ∈ Icc p q) : ∃ y ∈ Icc p q, IsClust x y := by
  obtain ⟨y, hy, h1⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently h
  exact ⟨y, hy, fun s hs => mapClusterPt_iff_frequently.1 h1 s hs⟩

namespace CoreData

variable (h : CoreData x a)
include h

lemma sub_self (t : ℝ) : rq x t - t = (t + a) * (t - 1 - a) := by rw [rq, h.eq]; ring

lemma apos : 0 < a := by linarith [h.half]

lemma rq_a : rq x a = -a := by rw [rq, h.eq]; ring

lemma rq_neg_a : rq x (-a) = -a := by rw [rq_neg, h.rq_a]

lemma iterate_neg_a (n : ℕ) : (rq x)^[n] (-a) = -a := Function.iterate_fixed h.rq_neg_a n

lemma x_lt : x < -a := by have := h.apos; have := h.eq; nlinarith

lemma x_ge : -2 ≤ x := by have := h.eq; nlinarith [h.apos, h.one]

/-- (F1): below the fixed point `1 + a` the points go down. -/
lemma rq_lt {t : ℝ} (h1 : -a < t) (h2 : t < 1 + a) : rq x t < t := by
  have := h.sub_self t
  nlinarith [mul_pos (show 0 < t + a by linarith) (show 0 < 1 + a - t by linarith)]

lemma lt_neg_a {t : ℝ} (h1 : -a < t) (h2 : t < a) : rq x t < -a := by
  have := h.rq_a
  rw [rq] at this ⊢
  nlinarith

lemma gt_neg_a {t : ℝ} (h1 : t < -a ∨ a < t) : -a < rq x t := by
  have := h.rq_a
  have := h.apos
  rw [rq] at *
  rcases h1 with h1 | h1 <;> nlinarith

lemma one_lt : 1 < a + a ^ 2 := by
  have h2 := h.two
  rw [rq, h.eq] at h2
  have := h.apos
  by_contra hcon
  nlinarith [mul_nonneg (show 0 ≤ a + a ^ 2 by positivity) (show 0 ≤ 1 - (a + a ^ 2) by linarith)]

/-- (F3): right of `-a` the map `f²` moves the points up. -/
lemma lt_sq {t : ℝ} (h1 : -a < t) (h2 : t ≤ 0) : t < rq x (rq x t) := by
  have e : rq x (rq x t) - t = (t + a) * (1 + a - t) * (a + a ^ 2 - 1 - t - t ^ 2) := by simp only [rq]; rw [h.eq]; ring
  have h3 : 0 < a + a ^ 2 - 1 - t - t ^ 2 := by
    nlinarith [h.one_lt, mul_nonneg (show 0 ≤ t + a by linarith) (neg_nonneg.2 h2), mul_nonneg (neg_nonneg.2 h2) (sub_nonneg.2 h.one)]
  have := mul_pos (mul_pos (show 0 < t + a by linarith) (show 0 < 1 + a - t by linarith)) h3
  linarith

lemma sq_lt_sq {s t : ℝ} (h1 : -a ≤ s) (h2 : s < t) (h3 : t ≤ 0) : rq x (rq x s) < rq x (rq x t) := by
  have e1 : rq x t < rq x s := by simp only [rq]; nlinarith
  have e2 : rq x s ≤ -a := by have := h.rq_a; have := h.apos; simp only [rq] at *; nlinarith
  have := h.apos
  simp only [rq] at e1 e2 ⊢
  nlinarith

/-- The critical orbit is in `[x, f²(0)]`. -/
lemma mem_core {t : ℝ} (ht : t ∈ Icc x (rq x x)) : rq x t ∈ Icc x (rq x x) := by
  have h1 := h.x_ge
  obtain ⟨h2, h3⟩ := ht
  have hx := h.x_lt
  have := h.apos
  simp only [rq] at *
  constructor
  · nlinarith [sq_nonneg t]
  · have : t ≤ -x := by nlinarith
    nlinarith

lemma orbit_mem (n : ℕ) : (rq x)^[n + 1] 0 ∈ Icc x (rq x x) := by
  induction n with
  | zero =>
    have : (rq x)^[0 + 1] 0 = x := by simp [rq]
    rw [this]
    exact ⟨le_rfl, by linarith [h.two, h.x_lt, h.apos]⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.mem_core ih

lemma clust_mem {y : ℝ} (hy : IsClust x y) : y ∈ Icc x (rq x x) := by
  by_contra hcon
  obtain ⟨n, hn, h1⟩ := frequently_atTop.1 (hy _ (isClosed_Icc.isOpen_compl.mem_nhds hcon)) 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact h1 (h.orbit_mem m)

/-! ### The inverse branch -/

lemma sqrt_bounds {t : ℝ} (ht : t ∈ Icc (-a) (rq x x)) : a ≤ Real.sqrt (t - x) ∧ Real.sqrt (t - x) ≤ -x := by
  have hx := h.x_lt
  have := h.apos
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    linarith [ht.1, h.eq]
  · refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have := ht.2
    rw [rq] at this
    linarith [neg_sq x]

/-- `f(ψ(t)) = -√(t - x)`. -/
lemma rq_psi {t : ℝ} (ht : t ∈ Icc (-a) (rq x x)) : rq x (psiR x t) = -Real.sqrt (t - x) := by
  rw [rq, psiR, neg_sq, Real.sq_sqrt (by linarith [(h.sqrt_bounds ht).2])]; ring

lemma rq_psi_le {t : ℝ} (ht : t ∈ Icc (-a) (rq x x)) : rq x (psiR x t) ≤ -a := by
  rw [h.rq_psi ht]; linarith [(h.sqrt_bounds ht).1]

lemma sq_psi {t : ℝ} (ht : t ∈ Icc (-a) (rq x x)) : rq x (rq x (psiR x t)) = t := by
  rw [h.rq_psi ht, rq, neg_sq, Real.sq_sqrt (by linarith [ht.1, h.x_lt])]; ring

lemma psi_ge {t : ℝ} (ht : t ∈ Icc (-a) (rq x x)) : -a ≤ psiR x t := by
  have := h.apos
  refine neg_le_neg (Real.sqrt_le_iff.2 ⟨this.le, ?_⟩)
  linarith [(h.sqrt_bounds ht).1, h.eq]

lemma psi_mem {t : ℝ} (ht : t ∈ Icc (-a) (rq x x)) : psiR x t ∈ Icc (-a) (rq x x) :=
  ⟨h.psi_ge ht, (psiR_nonpos x t).trans (by linarith [h.two, h.apos])⟩

lemma psi_lt_psi {s t : ℝ} (hs : s ∈ Icc (-a) (rq x x)) (ht : t ∈ Icc (-a) (rq x x)) (hst : s < t) : psiR x s < psiR x t := by
  by_contra hcon
  rcases (not_lt.1 hcon).eq_or_lt with e | e
  · have := h.sq_psi hs
    rw [← e, h.sq_psi ht] at this
    linarith
  · have := h.sq_lt_sq (h.psi_ge ht) e (psiR_nonpos x s)
    rw [h.sq_psi hs, h.sq_psi ht] at this
    linarith

lemma neg_a_mem : -a ∈ Icc (-a) (rq x x) := ⟨le_rfl, by linarith [h.two, h.apos]⟩

lemma a_mem : a ∈ Icc (-a) (rq x x) := ⟨by linarith [h.apos], h.two.le⟩

lemma psi_neg_a : psiR x (-a) = -a := by
  refine le_antisymm ?_ (h.psi_ge h.neg_a_mem)
  by_contra hcon
  have := h.lt_sq (not_le.1 hcon) (psiR_nonpos _ _)
  rw [h.sq_psi h.neg_a_mem] at this
  linarith

lemma psi_gt {t : ℝ} (h1 : -a < t) (h2 : t ≤ rq x x) : -a < psiR x t := by
  have := h.psi_lt_psi h.neg_a_mem ⟨h1.le, h2⟩ h1
  rwa [h.psi_neg_a] at this

lemma psi_lt {t : ℝ} (h1 : -a < t) (h2 : t ≤ rq x x) : psiR x t < t := by
  have := h.lt_sq (h.psi_gt h1 h2) (psiR_nonpos _ _)
  rwa [h.sq_psi ⟨h1.le, h2⟩] at this

lemma iter_mem {t : ℝ} (ht : t ∈ Icc (-a) (rq x x)) (m : ℕ) : (psiR x)^[m] t ∈ Icc (-a) (rq x x) := by
  induction m with
  | zero => exact ht
  | succ m ih => rw [Function.iterate_succ_apply']; exact h.psi_mem ih

lemma iter_gt {t : ℝ} (h1 : -a < t) (h2 : t ≤ rq x x) (m : ℕ) : -a < (psiR x)^[m] t := by
  induction m with
  | zero => exact h1
  | succ m ih => rw [Function.iterate_succ_apply']; exact h.psi_gt ih (h.iter_mem ⟨h1.le, h2⟩ m).2

lemma iter_lt_iter {s t : ℝ} (hs : s ∈ Icc (-a) (rq x x)) (ht : t ∈ Icc (-a) (rq x x)) (hst : s < t) (m : ℕ) : (psiR x)^[m] s < (psiR x)^[m] t := by
  induction m with
  | zero => exact hst
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact h.psi_lt_psi (h.iter_mem hs m) (h.iter_mem ht m) ih

lemma iter_succ_le {t : ℝ} (h1 : -a < t) (h2 : t ≤ rq x x) (m : ℕ) : (psiR x)^[m + 1] t ≤ (psiR x)^[m] t := by
  rw [Function.iterate_succ_apply']; exact (h.psi_lt (h.iter_gt h1 h2 m) (h.iter_mem ⟨h1.le, h2⟩ m).2).le

/-- For `m ≥ 1` the point `ψ^m(t)` is at most `ψ(t)`. -/
lemma iter_le_psi {t : ℝ} (h1 : -a < t) (h2 : t ≤ rq x x) {m : ℕ} (hm : 1 ≤ m) : (psiR x)^[m] t ≤ psiR x t :=
  antitone_nat_of_succ_le (f := fun m => (psiR x)^[m] t) (h.iter_succ_le h1 h2) hm

/-- **The iterates of the inverse branch tend to `-a`.** -/
lemma tendsto_iter {t : ℝ} (h1 : -a < t) (h2 : t ≤ rq x x) : Tendsto (fun m => (psiR x)^[m] t) atTop (𝓝 (-a)) := by
  obtain ⟨L, hL, h3, h4⟩ := exists_fixed_of_antitone (continuous_psiR x) (h.iter_mem ⟨h1.le, h2⟩) (h.iter_succ_le h1 h2)
  rcases hL.1.eq_or_lt with e | e
  · rwa [← e] at h3
  · exact absurd h4 (h.psi_lt e hL.2).ne

/-! ### The limit points of the critical orbit -/

/-- **The climb.** The iterates of `f²` of a point near `-a`, on the right, pass `[s, f²(s))`. -/
lemma climb {s t : ℝ} (hs2 : s ≤ 0) (ht1 : -a < t) (ht2 : t < rq x (rq x s)) : ∃ n, (rq x)^[n] t ∈ Ico s (rq x (rq x s)) := by
  classical
  rcases le_or_gt s t with h1 | h1
  · exact ⟨0, h1, ht2⟩
  set g : ℝ → ℝ := (rq x)^[2] with hg
  have hgs : ∀ u, g u = rq x (rq x u) := fun u => rfl
  have hex : ∃ n, s ≤ g^[n] t := by
    by_contra hcon
    push Not at hcon
    have key : ∀ n, t ≤ g^[n] t → g^[n] t ≤ g^[n + 1] t := fun n h4 => by
      rw [Function.iterate_succ_apply', hgs]; exact (h.lt_sq (by linarith) ((hcon n).le.trans hs2)).le
    have h3 : ∀ n, t ≤ g^[n] t := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact ih.trans (key n ih)
    obtain ⟨L, hL, e⟩ := exists_fixed_of_monotone (continuous_rq_iterate x 2) (p := t) (q := s) (t := t) (fun n => ⟨h3 n, (hcon n).le⟩) fun n => key n (h3 n)
    exact absurd e (h.lt_sq (by linarith [hL.1]) (hL.2.trans hs2)).ne'
  obtain ⟨h2, h3⟩ : s ≤ g^[Nat.find hex] t ∧ ∀ m < Nat.find hex, g^[m] t < s := ⟨Nat.find_spec hex, fun m hm => not_le.1 (Nat.find_min hex hm)⟩
  set n := Nat.find hex
  have hge : ∀ m ≤ n, -a < g^[m] t := fun m => by
    induction m with
    | zero => exact fun _ => ht1
    | succ m ih =>
      intro hm
      have h4 := ih (by omega)
      rw [Function.iterate_succ_apply', hgs]
      linarith [h.lt_sq h4 ((h3 m (by omega)).le.trans hs2)]
  have hn : n ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (not_le.2 h1)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨2 * n, ?_, ?_⟩
  · rw [Function.iterate_mul]; exact h2
  · rw [Function.iterate_mul]
    show g^[n] t < _
    rw [hm, Function.iterate_succ_apply', hgs]
    exact h.sq_lt_sq (hge m (by omega)).le (h3 m (by omega)) hs2

/-- **The descent.** A limit point `t ≥ a` falls on `-a`, if no limit point is in `(a, q)`, and `f` maps the limit points `≥ q` to points `≥ a`. -/
lemma descend {q : ℝ} (hq : ∀ s, IsClust x s → a < s → s < q → False) (hq' : ∀ s, IsClust x s → a < s → q ≤ s → a ≤ rq x s) {t : ℝ} (ht : IsClust x t)
    (hta : a ≤ t) : ∃ n, (rq x)^[n] t = -a := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n, a ≤ (rq x)^[n] t := fun n => by
    induction n with
    | zero => exact hta
    | succ n ih =>
      have h1 : (rq x)^[n] t ≠ a := fun e => hcon (n + 1) (by rw [Function.iterate_succ_apply', e, h.rq_a])
      have h2 := lt_of_le_of_ne ih h1.symm
      rw [Function.iterate_succ_apply']
      exact hq' _ (ht.iterate n) h2 (not_lt.1 (hq _ (ht.iterate n) h2))
  have h3 : ∀ n, (rq x)^[n] t ∈ Icc a (rq x x) := fun n => ⟨key n, (h.clust_mem (ht.iterate n)).2⟩
  have := h.apos
  obtain ⟨L, hL, -, e⟩ := exists_fixed_of_antitone (continuous_rq x) h3 fun n => by
    rw [Function.iterate_succ_apply']; exact (h.rq_lt (by linarith [key n]) ((h3 n).2.trans_lt h.beta)).le
  exact absurd e (h.rq_lt (by linarith [hL.1]) (hL.2.trans_lt h.beta)).ne

lemma e_bounds : -a < psiR x a ∧ psiR x a ≤ 0 := ⟨h.psi_gt (by linarith [h.apos]) h.two.le, psiR_nonpos _ _⟩

/-- **There is a limit point in `(-a, a)`.** -/
theorem exists_clust (hne : ∀ n, (rq x)^[n] 0 ≠ -a) : ∃ y, IsClust x y ∧ -a < y ∧ y < a := by
  by_contra hcon
  have H : ∀ y, IsClust x y → -a < y → a ≤ y := fun y hy h1 => by
    by_contra h2; exact hcon ⟨y, hy, h1, not_le.1 h2⟩
  have ha := h.apos
  -- every limit point falls on `-a`
  have hland : ∀ y, IsClust x y → ∃ n, (rq x)^[n] y = -a := fun y hy => by
    have h1 : ∀ s, IsClust x s → a ≤ s → ∃ n, (rq x)^[n] s = -a := fun s hs hsa =>
      h.descend (q := a) (fun _ _ h2 h3 => by linarith) (fun s hs h2 _ => H _ hs.map (h.gt_neg_a (Or.inr h2))) hs hsa
    rcases lt_trichotomy y (-a) with h2 | h2 | h2
    · obtain ⟨n, hn⟩ := h1 _ hy.map (H _ hy.map (h.gt_neg_a (Or.inl h2)))
      exact ⟨n + 1, hn⟩
    · exact ⟨0, h2⟩
    · exact h1 y hy (H y hy h2)
  obtain ⟨y, -, hy⟩ := exists_clust_of_frequently (x := x) (p := x) (q := rq x x) (Eventually.frequently (eventually_atTop.2 ⟨1, fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h.orbit_mem m⟩))
  obtain ⟨n, hn⟩ := hland y hy
  have hca : IsClust x (-a) := hn ▸ hy.iterate n
  obtain ⟨he1, he2⟩ := h.e_bounds
  set e := psiR x a with he
  have hge : rq x (rq x e) = a := h.sq_psi h.a_mem
  have hemem : e ∈ Icc (-a) (rq x x) := h.psi_mem h.a_mem
  set s := psiR x e with hs
  have hs1 : -a < s := h.psi_gt he1 hemem.2
  have hgs : rq x (rq x s) = e := h.sq_psi hemem
  -- the orbit passes `[ψ(e), e)` infinitely often
  have hfr : ∃ᶠ n in atTop, (rq x)^[n] 0 ∈ Icc s e := by
    have hV : {t | t < e ∧ rq x t < e} ∈ 𝓝 (-a) :=
      ((isOpen_Iio (a := e)).inter ((isOpen_Iio (a := e)).preimage (continuous_rq x))).mem_nhds ⟨he1, by show rq x (-a) < e; rw [h.rq_neg_a]; exact he1⟩
    rw [frequently_atTop]
    intro X
    obtain ⟨n, hn, h1, h2⟩ := frequently_atTop.1 (hca _ hV) X
    obtain ⟨m, hm, h3, h4⟩ : ∃ m, X ≤ m ∧ -a < (rq x)^[m] 0 ∧ (rq x)^[m] 0 < e := by
      rcases lt_or_gt_of_ne (hne n) with h3 | h3
      · exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply']; exact h.gt_neg_a (Or.inl h3), by rw [Function.iterate_succ_apply']; exact h2⟩
      · exact ⟨n, hn, h3, h1⟩
    obtain ⟨k, hk⟩ := h.climb (psiR_nonpos _ _) h3 (by rw [hgs]; exact h4)
    rw [hgs, ← Function.iterate_add_apply] at hk
    exact ⟨k + m, by omega, hk.1, hk.2.le⟩
  obtain ⟨w, hw, hw'⟩ := exists_clust_of_frequently hfr
  linarith [H w hw' (by linarith [hw.1]), hw.2]

/-! ### The periodic points -/

/-- **Periodic points near a point that falls on `-a`.** -/
lemma exists_cyc (M : ℕ) {k : ℕ} {r w : ℝ} (hr : -a < r ∧ r ≤ rq x x) (hw : -a < w ∧ w ≤ rq x x) (hkr : (rq x)^[k] r = -a) (hkw : -a < (rq x)^[k] w) :
    ∃ m t, M ≤ m ∧ Btw t r w ∧ (rq x)^[k] t = (psiR x)^[m] t := by
  obtain ⟨m, hm1, hm⟩ := ((eventually_ge_atTop M).and ((h.tendsto_iter hw.1 hw.2).eventually (gt_mem_nhds hkw))).exists
  have hc : Continuous fun t => (rq x)^[k] t - (psiR x)^[m] t := (continuous_rq_iterate x k).sub ((continuous_psiR x).iterate m)
  have h1 : (rq x)^[k] r - (psiR x)^[m] r < 0 := by rw [hkr]; linarith [h.iter_gt hr.1 hr.2 m]
  have h2 : 0 < (rq x)^[k] w - (psiR x)^[m] w := by linarith
  obtain ⟨t, ht, e⟩ := uIcc_subset_image hc r w (mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩))
  have e' : (rq x)^[k] t - (psiR x)^[m] t = 0 := e
  have n1 : t ≠ r := fun e1 => by rw [e1] at e'; linarith
  have n2 : t ≠ w := fun e1 => by rw [e1] at e'; linarith
  refine ⟨m, t, hm1, ?_, by linarith⟩
  rcases mem_uIcc.1 ht with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨lt_of_le_of_ne h3 n1.symm, lt_of_le_of_ne h4 n2⟩
  · exact Or.inr ⟨lt_of_le_of_ne h3 n2.symm, lt_of_le_of_ne h4 n1⟩

/-- `f²` undoes the inverse branch. -/
lemma iterate_psi {t : ℝ} (ht : t ∈ Icc (-a) (rq x x)) (i j : ℕ) : (rq x)^[2 * i] ((psiR x)^[i + j] t) = (psiR x)^[j] t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, Function.iterate_add_apply, show i + 1 + j = i + j + 1 by ring, Function.iterate_succ_apply' (psiR x)]
    show (rq x)^[2 * i] (rq x (rq x (psiR x _))) = _
    rw [h.sq_psi (h.iter_mem ht _), ih]

variable {k m : ℕ} {t : ℝ}

/-- The points `ψ^i(t)`, `i ≤ m`, are in the cycle. -/
lemma psi_mem_orbit (ht : t ∈ Icc (-a) (rq x x)) (e : (rq x)^[k] t = (psiR x)^[m] t) {i : ℕ} (hi : i ≤ m) :
    (psiR x)^[i] t ∈ range fun n => (rq x)^[n] t := by
  refine ⟨2 * (m - i) + k, ?_⟩
  show (rq x)^[2 * (m - i) + k] t = _
  rw [Function.iterate_add_apply, e]
  have := h.iterate_psi ht (m - i) i
  rwa [Nat.sub_add_cancel hi] at this

/-- **The points of the cycle**: the first `k` ones, and points `≤ ψ(t)`. -/
lemma orbit_cases (h1 : -a < t) (h2 : t ≤ rq x x) (hk : 1 ≤ k) (hm : 1 ≤ m) (e : (rq x)^[k] t = (psiR x)^[m] t) (n : ℕ) :
    (∃ i < k, (rq x)^[n] t = (rq x)^[i] t) ∨ (rq x)^[n] t ≤ psiR x t := by
  have ht : t ∈ Icc (-a) (rq x x) := ⟨h1.le, h2⟩
  suffices H : (∃ i < k, (rq x)^[n] t = (rq x)^[i] t) ∨ (∃ j, 1 ≤ j ∧ (rq x)^[n] t = (psiR x)^[j] t) ∨ ∃ j, 1 ≤ j ∧ (rq x)^[n] t = rq x ((psiR x)^[j] t) by
    rcases H with H | ⟨j, hj, e1⟩ | ⟨j, hj, e1⟩
    · exact Or.inl H
    · exact Or.inr (e1 ▸ h.iter_le_psi h1 h2 hj)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine Or.inr (e1 ▸ ?_)
      rw [Function.iterate_succ_apply']
      exact (h.rq_psi_le (h.iter_mem ht i)).trans (h.psi_ge ht)
  induction n with
  | zero => exact Or.inl ⟨0, by omega, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨i, hi, e1⟩ | ⟨j, hj, e1⟩ | ⟨j, hj, e1⟩
    · rw [e1, ← Function.iterate_succ_apply' (rq x)]
      rcases Nat.lt_or_ge (i + 1) k with h3 | h3
      · exact Or.inl ⟨i + 1, h3, rfl⟩
      · exact Or.inr (Or.inl ⟨m, hm, by rw [show i.succ = k by omega, e]⟩)
    · exact Or.inr (Or.inr ⟨j, hj, by rw [e1]⟩)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [e1, Function.iterate_succ_apply', h.sq_psi (h.iter_mem ht i)]
      rcases Nat.eq_zero_or_pos i with rfl | h3
      · exact Or.inl ⟨0, by omega, rfl⟩
      · exact Or.inr (Or.inl ⟨i, h3, rfl⟩)

/-- The cycle of `t`. -/
lemma realCycles_orbit (h1 : -a < t) (h2 : t ≤ rq x x) (hk : 1 ≤ k) (e : (rq x)^[k] t = (psiR x)^[m] t) : RealCycles x (range fun n => (rq x)^[n] t) := by
  have hper : (rq x)^[2 * m + k] t = t := by
    rw [Function.iterate_add_apply, e]
    simpa using h.iterate_psi ⟨h1.le, h2⟩ m 0
  have hp : 0 < 2 * m + k := by omega
  have hP : Function.IsPeriodicPt (rq x) (2 * m + k) t := hper
  refine ⟨((finite_Iio (2 * m + k)).image fun n => (rq x)^[n] t).subset ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n % (2 * m + k), Nat.mod_lt _ hp, hP.iterate_mod_apply n⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨2 * m + k, hp, hP.apply_iterate n⟩
  · rintro _ ⟨n, rfl⟩ hf
    -- a fixed point in the cycle is `t`
    exfalso
    have hf' : rq x ((rq x)^[n] t) = (rq x)^[n] t := hf
    have h3 : (rq x)^[(2 * m + k) * n] ((rq x)^[n] t) = (rq x)^[n] t := Function.iterate_fixed hf' _
    have h4 : (rq x)^[n] t = t := by
      obtain ⟨l, hl⟩ : ∃ l, (2 * m + k) * n = n + l := ⟨(2 * m + k) * n - n, by have := Nat.le_mul_of_pos_left n hp; omega⟩
      have h5 : (rq x)^[l] ((rq x)^[n] t) = t := by
        rw [← Function.iterate_add_apply, add_comm, ← hl]; exact hP.mul_const n
      rwa [Function.iterate_fixed hf'] at h5
    rw [h4] at hf'
    exact absurd hf' (h.rq_lt h1 (h2.trans_lt h.beta)).ne

lemma realCycles_a : RealCycles x {-a} where
  fin := finite_singleton _
  maps t ht := by rw [mem_singleton_iff] at *; rw [ht, h.rq_neg_a]
  per t ht := by rw [mem_singleton_iff] at ht; exact ⟨1, le_rfl, by rw [ht, Function.iterate_one, h.rq_neg_a]⟩
  beta t ht _ := by rw [mem_singleton_iff] at ht; linarith [h.apos]

/-! ### The two cases -/

/-- The set of the parameters of the graph: `P` is a set of cycles with `-a ∈ P`, and `u, v ∈ P` such that `(-v, -u)` has a limit point and no point of `P`. -/
def Good (x a : ℝ) : Prop := ∃ P u v y, RealCycles x P ∧ -a ∈ P ∧ u ∈ P ∧ v ∈ P ∧ IsClust x y ∧ y ∈ Ioo (-v) (-u) ∧ ∀ t ∈ P, t ∉ Ioo (-v) (-u)

/-- A periodic point as near to `a` as we like, on the left. -/
lemma exists_cyc_a (M : ℕ) {S : Set ℝ} (hS : S ∈ 𝓝 a) : ∃ m t, M ≤ m ∧ t ∈ S ∧ 0 < t ∧ t < a ∧ (rq x)^[2] t = (psiR x)^[m] t := by
  have ha := h.apos
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (inter_mem hS (lt_mem_nhds ha)) (exists_lt a)
  have hw : (l + a) / 2 ∈ S ∩ Ioi 0 := hsub ⟨by linarith, by linarith⟩
  have hw0 : 0 < (l + a) / 2 := hw.2
  have h2 := h.two
  obtain ⟨m, t, hm, ht, e⟩ := h.exists_cyc M (k := 2) (r := a) (w := (l + a) / 2) ⟨by linarith, h2.le⟩ ⟨by linarith, by linarith⟩
    (by show rq x (rq x a) = -a; rw [h.rq_a, h.rq_neg_a]) (h.gt_neg_a (Or.inl (h.lt_neg_a (by linarith) (by linarith))))
  rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · linarith
  · have := hsub ⟨by linarith, h4.le⟩
    exact ⟨m, t, hm, this.1, this.2, h4, e⟩

/-- The points of the cycle of the last lemma. -/
lemma orbit_two (h1 : 0 < t) (h2 : t < a) (hm : 1 ≤ m) (e : (rq x)^[2] t = (psiR x)^[m] t) {s : ℝ} (hs : s ∈ (range fun n => (rq x)^[n] t) ∪ {-a}) :
    s = t ∨ s ≤ 0 := by
  have ha := h.apos
  rcases hs with ⟨n, rfl⟩ | hs
  · rcases h.orbit_cases (by linarith) (by linarith [h.two]) one_le_two hm e n with ⟨i, hi, e1⟩ | h3
    · interval_cases i
      · exact Or.inl e1
      · refine Or.inr (e1.le.trans ?_)
        rw [Function.iterate_one]
        linarith [h.lt_neg_a (by linarith) h2]
    · exact Or.inr (h3.trans (psiR_nonpos _ _))
  · rw [mem_singleton_iff] at hs
    exact Or.inr (by linarith)

/-- **Case 1a**: a limit point in `(-ψ(a), a)`. -/
lemma good_inner {y : ℝ} (hy : IsClust x y) (h1 : -psiR x a < y) (h2 : y < a) : Good x a := by
  have ha := h.apos
  have h3 := h.two
  obtain ⟨i, hi, hi1⟩ := ((eventually_ge_atTop 1).and ((h.tendsto_iter (t := a) (by linarith) h3.le).eventually (gt_mem_nhds (show -a < -y by linarith)))).exists
  have hia := h.iter_gt (t := a) (by linarith) h3.le i
  have hS : {t | -y < psiR x t ∧ -(psiR x)^[i] t < t} ∈ 𝓝 a :=
    ((isOpen_lt continuous_const (continuous_psiR x)).inter (isOpen_lt ((continuous_psiR x).iterate i).neg continuous_id)).mem_nhds
      ⟨by show -y < psiR x a; linarith, by show -(psiR x)^[i] a < a; linarith⟩
  obtain ⟨m, t, hm, ⟨h4, h5⟩, h6, h7, e⟩ := h.exists_cyc_a i hS
  have ht : t ∈ Icc (-a) (rq x x) := ⟨by linarith, by linarith⟩
  refine ⟨_, (psiR x)^[i] t, psiR x t, y, (h.realCycles_orbit (by linarith) ht.2 one_le_two e).union h.realCycles_a, Or.inr rfl,
    Or.inl (h.psi_mem_orbit ht e hm), Or.inl (h.psi_mem_orbit (i := 1) ht e (hi.trans hm)), hy, ⟨by linarith, ?_⟩, ?_⟩
  · linarith [h.iter_lt_iter ht h.a_mem h7 i]
  · rintro s hs ⟨h8, h9⟩
    rcases h.orbit_two h6 h7 (hi.trans hm) e hs with rfl | h10
    · linarith
    · linarith [psiR_nonpos x t]

/-- **Case 1b**: a limit point in `(a, -f(ψ(a)))`. -/
lemma good_outer {y : ℝ} (hy : IsClust x y) (h1 : a < y) (h2 : y < -rq x (psiR x a)) : Good x a := by
  have ha := h.apos
  have h3 := h.two
  have hS : {t | rq x (psiR x t) < -y} ∈ 𝓝 a :=
    (isOpen_lt ((continuous_rq x).comp (continuous_psiR x)) continuous_const).mem_nhds (by show rq x (psiR x a) < -y; linarith)
  obtain ⟨m, t, hm, h4, h6, h7, e⟩ := h.exists_cyc_a 1 hS
  have h4' : rq x (psiR x t) < -y := h4
  have ht : t ∈ Icc (-a) (rq x x) := ⟨by linarith, by linarith⟩
  have hC := h.realCycles_orbit (by linarith) ht.2 one_le_two e
  refine ⟨_, rq x (psiR x t), -a, y, hC.union h.realCycles_a, Or.inr rfl, Or.inl (hC.maps _ (h.psi_mem_orbit (i := 1) ht e hm)), Or.inr rfl, hy,
    ⟨by linarith, by linarith⟩, ?_⟩
  rintro s hs ⟨h8, h9⟩
  rcases h.orbit_two h6 h7 hm e hs with rfl | h10 <;> linarith

omit h in
/-- Only finitely many points fall on a given point after `n` steps. -/
lemma finite_iterate_eq (x b : ℝ) (n : ℕ) : {t | (rq x)^[n] t = b}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : {t | (rq x)^[n + 1] t = b} = rq x ⁻¹' {t | (rq x)^[n] t = b} := by ext t; simp [Function.iterate_succ_apply]
    rw [this]
    refine ih.preimage' fun s _ => ((finite_singleton (Real.sqrt (s - x))).union (finite_singleton (-Real.sqrt (s - x)))).subset fun t ht => ?_
    have h1 : t ^ 2 + x = s := ht
    have h2 : t ^ 2 = Real.sqrt (s - x) ^ 2 := by rw [Real.sq_sqrt (by nlinarith [sq_nonneg t])]; linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2

/-- **Periodic points on a given side of a point `r ∈ (-a, a)` that falls on `-a`**, as near as we like. -/
lemma exists_cyc_side {n : ℕ} {r w₀ : ℝ} (hr : -a < r ∧ r < a) (hw₀ : -a < w₀ ∧ w₀ < a) (hne : r ≠ w₀) (hrn : (rq x)^[n] r = -a) :
    ∃ k m t, 1 ≤ k ∧ k ≤ n + 1 ∧ 1 ≤ m ∧ Btw t r w₀ ∧ (rq x)^[k] t = (psiR x)^[m] t := by
  have h3 := h.two
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun e => by rw [e] at hrn; exact hr.1.ne' hrn
  -- a point between `r` and `w₀` that does not fall on `-a` after `n` steps
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ Ioo (min r w₀) (max r w₀), (rq x)^[n] w ≠ -a := by
    obtain ⟨w, hw, h4⟩ := (Ioo_infinite (min_lt_max.2 hne)).exists_notMem_finite (finite_iterate_eq x (-a) n)
    exact ⟨w, hw, h4⟩
  have hwa : -a < w ∧ w < a := ⟨(lt_min hr.1 hw₀.1).trans hw.1, hw.2.trans (max_lt hr.2 hw₀.2)⟩
  obtain ⟨k, hk1, hk2, hkr, hkw⟩ : ∃ k, 1 ≤ k ∧ k ≤ n + 1 ∧ (rq x)^[k] r = -a ∧ -a < (rq x)^[k] w := by
    rcases lt_or_gt_of_ne hwn with h4 | h4
    · exact ⟨n + 1, by omega, le_rfl, by rw [Function.iterate_succ_apply', hrn, h.rq_neg_a],
        by rw [Function.iterate_succ_apply']; exact h.gt_neg_a (Or.inl h4)⟩
    · exact ⟨n, hn, by omega, hrn, h4⟩
  obtain ⟨m, t, hm, ht, e⟩ := h.exists_cyc 1 ⟨hr.1, by linarith⟩ ⟨hwa.1, by linarith⟩ hkr hkw
  refine ⟨k, m, t, hk1, hk2, hm, ?_, e⟩
  rcases lt_or_gt_of_ne hne with h4 | h4
  · rw [min_eq_left h4.le, max_eq_right h4.le] at hw
    rcases ht with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact Or.inl ⟨h5, h6.trans hw.2⟩
    · linarith [hw.1]
  · rw [min_eq_right h4.le, max_eq_left h4.le] at hw
    rcases ht with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · linarith [hw.2]
    · exact Or.inr ⟨hw.1.trans h5, h6⟩

/-- **Case 2**: a limit point `y ≠ 0` in `[ψ(a), -ψ(a)]` that falls on `-a`. The cycles are on both sides of `-y`. -/
lemma good_center {y : ℝ} (hy : IsClust x y) (h1 : psiR x a ≤ y) (h2 : y ≤ -psiR x a) (hy0 : y ≠ 0) {n : ℕ} (hn : (rq x)^[n] y = -a) : Good x a := by
  have ha := h.apos
  have h3 := h.two
  obtain ⟨he1, he2⟩ := h.e_bounds
  have hyr : -a < -y ∧ -y < a := ⟨by linarith, by linarith⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun e => by
    rw [e, Function.iterate_zero_apply] at hn; linarith
  have hneg : ∀ i, 1 ≤ i → (rq x)^[i] (-y) = (rq x)^[i] y := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, rq_neg]
  -- the first points of the orbit of `-y` are not `y`
  have hav : ∀ i, (rq x)^[i] (-y) ≠ y := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · intro e
      rw [Function.iterate_zero_apply] at e
      exact hy0 (by linarith)
    · intro e
      rw [hneg i hi] at e
      have h4 : (rq x)^[i * n] y = y := (show Function.IsPeriodicPt (rq x) i y from e).mul_const n
      obtain ⟨l, hl⟩ : ∃ l, i * n = l + n := ⟨i * n - n, by have := Nat.le_mul_of_pos_left n hi; omega⟩
      rw [hl, Function.iterate_add_apply, hn, h.iterate_neg_a] at h4
      linarith
  have hpsi : psiR x (-y) < y := by
    rcases le_or_gt 0 y with h4 | h4
    · exact (psiR_nonpos _ _).trans_lt (lt_of_le_of_ne h4 hy0.symm)
    · by_contra hcon
      have h5 : -y ∈ Icc (-a) (rq x x) := ⟨by linarith, by linarith⟩
      have h6 : rq x (rq x y) ≤ rq x (rq x (psiR x (-y))) := by
        rcases (not_lt.1 hcon).eq_or_lt with e | e
        · rw [← e]
        · exact (h.sq_lt_sq (by linarith) e (psiR_nonpos _ _)).le
      have h7 : a ≤ rq x (rq x y) := by
        have h8 := h.sq_psi h.a_mem
        rcases h1.eq_or_lt with e | e
        · rw [← e, h8]
        · have := h.sq_lt_sq he1.le e h4.le
          linarith
      rw [h.sq_psi h5] at h6
      linarith
  -- a neighbourhood
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (-y, y), (∀ i ∈ Finset.range (n + 1), (rq x)^[i] q.1 ≠ q.2) ∧ psiR x q.1 < q.2 ∧ -a < q.2 := by
    refine ((Finset.eventually_all _).2 fun i _ => ?_).and (.and ?_ ?_)
    · exact (isOpen_ne_fun ((continuous_rq_iterate x i).comp continuous_fst) continuous_snd).mem_nhds (hav i)
    · exact (isOpen_lt ((continuous_psiR x).comp continuous_fst) continuous_snd).mem_nhds hpsi
    · exact (isOpen_lt continuous_const continuous_snd).mem_nhds (show -a < y by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (show 0 < min ε (min (a - y) (a + y)) from lt_min hε (lt_min (by linarith) (by linarith)))
  have d1 : δ < ε := hδ.trans_le (min_le_left _ _)
  have d2 : δ < a - y := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : δ < a + y := hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrn : (rq x)^[n] (-y) = -a := by rw [hneg n hn1, hn]
  -- a cycle near `-y` misses the points near `y`
  have key : ∀ {k m : ℕ} {t : ℝ}, 1 ≤ k → k ≤ n + 1 → 1 ≤ m → -y - δ < t → t < -y + δ → (rq x)^[k] t = (psiR x)^[m] t →
      RealCycles x (range fun n => (rq x)^[n] t) ∧ ∀ s ∈ range fun n => (rq x)^[n] t, s ∉ Ioo (y - δ) (y + δ) := by
    intro k m t hk1 hk2 hm h4 h5 e
    have h6 : -a < t := by linarith
    have h7 : t ≤ rq x x := by linarith
    refine ⟨h.realCycles_orbit h6 h7 hk1 e, ?_⟩
    rintro _ ⟨i, rfl⟩ ⟨h8, h9⟩
    obtain ⟨b1, b2, -⟩ := hball (y := (t, (rq x)^[i] t)) (by
      rw [Prod.dist_eq]
      exact max_lt ((abs_lt.2 ⟨by linarith, by linarith⟩ : |t - -y| < δ).trans d1) ((abs_lt.2 ⟨by linarith, by linarith⟩ : |(rq x)^[i] t - y| < δ).trans d1))
    rcases h.orbit_cases h6 h7 hk1 hm e i with ⟨l, hl, e1⟩ | h10
    · exact b1 l (Finset.mem_range.2 (by omega)) e1.symm
    · exact absurd b2 (not_lt.2 h10)
  obtain ⟨k₁, m₁, t₁, hk₁, hk₁', hm₁, ht₁, e₁⟩ := h.exists_cyc_side (w₀ := -y - δ) hyr ⟨by linarith, by linarith⟩ (by linarith [hδ0] |> fun h : -y - δ < -y => h.ne') hrn
  obtain ⟨k₂, m₂, t₂, hk₂, hk₂', hm₂, ht₂, e₂⟩ := h.exists_cyc_side (w₀ := -y + δ) hyr ⟨by linarith, by linarith⟩ (by linarith [hδ0] |> fun h : -y < -y + δ => h.ne) hrn
  have u1 : -y - δ < t₁ ∧ t₁ < -y := by rcases ht₁ with ⟨h4, h5⟩ | h4 <;> [constructor <;> linarith; exact h4]
  have u2 : -y < t₂ ∧ t₂ < -y + δ := by rcases ht₂ with h4 | ⟨h4, h5⟩ <;> [exact h4; constructor <;> linarith]
  obtain ⟨c1, g1⟩ := key hk₁ hk₁' hm₁ u1.1 (by linarith) e₁
  obtain ⟨c2, g2⟩ := key hk₂ hk₂' hm₂ (by linarith) u2.2 e₂
  refine ⟨_, t₁, t₂, y, (c1.union c2).union h.realCycles_a, Or.inr rfl, Or.inl (Or.inl ⟨0, rfl⟩), Or.inl (Or.inr ⟨0, rfl⟩), hy, ⟨by linarith, by linarith⟩, ?_⟩
  rintro s ((hs | hs) | hs) ⟨h4, h5⟩
  · exact g1 s hs ⟨by linarith, by linarith⟩
  · exact g2 s hs ⟨by linarith, by linarith⟩
  · rw [mem_singleton_iff] at hs
    linarith

/-- **A good set of real cycles always exists**, if the critical orbit does not fall on `-a`. -/
theorem good (hne : ∀ n, (rq x)^[n] 0 ≠ -a) : Good x a := by
  have ha := h.apos
  obtain ⟨he1, he2⟩ := h.e_bounds
  have hge : rq x (rq x (psiR x a)) = a := h.sq_psi h.a_mem
  -- a limit point in `[ψ(a), a)`
  obtain ⟨y, hy, h1, h2⟩ : ∃ y, IsClust x y ∧ psiR x a ≤ y ∧ y < a := by
    obtain ⟨y, hy, h1, h2⟩ := h.exists_clust hne
    obtain ⟨n, hn⟩ := h.climb he2 h1 (by rw [hge]; exact h2)
    rw [hge] at hn
    exact ⟨_, hy.iterate n, hn.1, hn.2⟩
  rcases lt_or_ge (-psiR x a) y with h3 | h3
  · exact h.good_inner hy h3 h2
  by_cases h4 : ∃ s, IsClust x s ∧ a < s ∧ s < -rq x (psiR x a)
  · obtain ⟨s, hs, h5, h6⟩ := h4
    exact h.good_outer hs h5 h6
  push Not at h4
  have h5 : rq x (psiR x a) ≤ -a := h.rq_psi_le h.a_mem
  -- `f` maps the points right of `-f(ψ(a))` right of `a`
  have h6 : a ≤ rq x (rq x y) := by
    have h7 : rq x y ≤ rq x (psiR x a) := by simp only [rq]; nlinarith
    have h8 : rq x (rq x (psiR x a)) ≤ rq x (rq x y) := by
      generalize rq x y = u at *
      generalize rq x (psiR x a) = v at *
      simp only [rq]; nlinarith
    linarith
  obtain ⟨n, hn⟩ := h.descend (q := -rq x (psiR x a)) (fun s hs h7 h8 => absurd (h4 s hs h7) (not_le.2 h8)) (fun s _ h7 h8 => by
    generalize rq x (psiR x a) = v at *
    simp only [rq] at hge ⊢; nlinarith) hy.map.map h6
  refine h.good_center hy h1 h3 (fun e => hne (n + 2) (by rw [Function.iterate_add_apply]; rw [e] at hn; exact hn)) (n := n + 2) ?_
  rw [Function.iterate_add_apply]; exact hn

end CoreData

/-! ## Lemma T -/

/-- The data of the core for a real `x ∈ M` with all cycles repelling, if `x` is not renormalizable and the critical orbit is not periodic after some steps. -/
lemma exists_coreData (hM : (x : ℂ) ∈ MandelbrotSet) (hrep : AllCyclesRepelling (x : ℂ)) (hren : ¬ RealRenormalizable x)
    (hfall : ∀ n m, 1 ≤ m → (rq x)^[m] ((rq x)^[n] 0) ≠ (rq x)^[n] 0) : ∃ a, CoreData x a := by
  have hx : x ∈ Icc (-2 : ℝ) (1 / 4) := by rw [← mandelbrot_real_slice]; exact hM
  obtain ⟨a, ha2, ha1, ha0⟩ : ∃ a : ℝ, x = -a - a ^ 2 ∧ a ≤ 1 ∧ -(1 / 2) ≤ a := by
    refine ⟨(Real.sqrt (1 - 4 * x) - 1) / 2, ?_, ?_, ?_⟩
    · have := Real.sq_sqrt (show 0 ≤ 1 - 4 * x by linarith [hx.2])
      linarith
    · have : Real.sqrt (1 - 4 * x) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [hx.1]⟩
      linarith
    · linarith [Real.sqrt_nonneg (1 - 4 * x)]
  have hfix : rq x (-a) = -a := by rw [rq, ha2]; ring
  have hhalf : 1 / 2 < a := by
    have h1 := hrep 1 le_rfl ((-a : ℝ) : ℂ) (by rw [Function.iterate_one, fc_ofReal, hfix])
    have h2 : deriv ((fc (x : ℂ))^[1]) ((-a : ℝ) : ℂ) = ((2 * -a : ℝ) : ℂ) := by
      rw [Function.iterate_one]
      have : HasDerivAt (fun z : ℂ => z ^ 2 + x) (2 * ((-a : ℝ) : ℂ)) ((-a : ℝ) : ℂ) := by simpa using (hasDerivAt_pow 2 ((-a : ℝ) : ℂ)).add_const (x : ℂ)
      rw [show fc (x : ℂ) = fun z : ℂ => z ^ 2 + x from funext fun z => fc_eq _ _, this.deriv]; push_cast; ring
    rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
    rcases lt_abs.1 h1 with h3 | h3 <;> linarith
  have h2 : (rq x)^[2] 0 = rq x x := by
    show rq x (rq x 0) = _
    rw [show rq x 0 = x by simp [rq]]
  have hxa : x < -a := by nlinarith
  refine ⟨a, ha2, hhalf, ha1, ?_, ?_⟩
  · -- otherwise the period `2`
    by_contra hcon
    rcases (not_lt.1 hcon).eq_or_lt with e | hlt
    · refine hfall 3 1 le_rfl ?_
      have h3 : (rq x)^[3] 0 = -a := by rw [Function.iterate_succ_apply', h2, e, ← rq_neg, hfix]
      rw [h3, Function.iterate_one, hfix]
    have hfa : rq x a = -a := by rw [← rq_neg, hfix]
    have hin : ∀ t, -a ≤ t → t ≤ a → x ≤ rq x t ∧ rq x t ≤ -a := fun t h3 h4 => by
      rw [rq] at hfa ⊢
      constructor <;> nlinarith [sq_nonneg t]
    refine hren ⟨2, a, le_rfl, by linarith, ?_, ?_, ?_⟩
    · show |rq x (rq x a)| = a
      rw [hfa, hfix, abs_neg, abs_of_pos (by linarith)]
    · rintro t ⟨h3, h4⟩
      obtain ⟨h5, h6⟩ := hin t h3 h4
      show rq x (rq x t) ∈ _
      generalize rq x t = u at *
      rw [rq] at hfa hlt ⊢
      constructor <;> nlinarith
    · intro k l hkl hl
      obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 1 := by omega
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
      have := (hin v hv.1.le hv.2.le).2
      have e' : rq x v = u := e
      linarith [hu.1]
  · refine lt_of_le_of_ne ?_ fun e => hfall 2 1 le_rfl (by rw [h2, e, Function.iterate_one, rq, ha2]; ring)
    have h3 : x ^ 2 ≤ (1 + a) ^ 2 := sq_le_sq' (by nlinarith) (by linarith)
    rw [rq]; nlinarith

/-- **Lemma T at every real parameter that is not renormalizable and has only repelling cycles.** Here "renormalizable" is meant on the intervals of the real line.
A critical orbit that falls on a cycle is allowed. -/
theorem nonempty_parameterRealization_of_real_not_renormalizable (hM : (x : ℂ) ∈ MandelbrotSet) (hrep : AllCyclesRepelling (x : ℂ))
    (hren : ¬ RealRenormalizable x) (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud) := by
  by_cases hfall : ∃ n m, 1 ≤ m ∧ (rq x)^[m] ((rq x)^[n] 0) = (rq x)^[n] 0
  · -- the critical orbit falls on a repelling cycle
    obtain ⟨n, m, hm, e⟩ := hfall
    have hz : (fc (x : ℂ))^[m] (((rq x)^[n] 0 : ℝ) : ℂ) = ((rq x)^[n] 0 : ℝ) := by rw [iterate_fc_ofReal, e]
    refine nonempty_parameterRealization_of_falls_repelling hz (hrep m hm _ hz) (k := m + n - 1) ?_ bud
    have h1 : (x : ℂ) = fc (x : ℂ) ((0 : ℝ) : ℂ) := by rw [fc_ofReal]; simp [rq]
    have h2 : ∀ k, (fc (x : ℂ))^[k] (x : ℂ) = (fc (x : ℂ))^[k.succ] ((0 : ℝ) : ℂ) := fun k => by rw [Function.iterate_succ_apply, ← h1]
    rw [h2, show (m + n - 1).succ = m + n by omega, Function.iterate_add_apply, iterate_fc_ofReal, hz]
  push Not at hfall
  obtain ⟨a, h⟩ := exists_coreData hM hrep hren hfall
  have hper : ∀ {P : Set ℝ}, RealCycles x P → ∀ n, (rq x)^[n] 0 ∉ P := fun hP n hn => by
    obtain ⟨m, hm, e⟩ := hP.per _ hn
    exact hfall n m hm e
  obtain ⟨P, u, v, y, hP, haP, hu, hv, hy, hyI, hgap⟩ := h.good fun n e => hfall n 1 le_rfl (by rw [e, Function.iterate_one, h.rq_neg_a])
  exact parameterRealization_of_real_cycles hP hM hrep (hper hP)
    (fun j hj => exists_cut_of_not_renormalizable hren hP.maps h.apos h.rq_a haP h.x_lt (hper hP) (fun i hi => hfall 0 i hi) hj) hu hv hgap
    (hy _ (Ioo_mem_nhds hyI.1 hyI.2)) bud

/-- **A parameter with an attracting cycle is in the interior of `M`.** -/
lemma mem_interior_of_attracting {c z : ℂ} {n : ℕ} (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h1 : ‖deriv ((fc c)^[n]) z‖ < 1) : c ∈ interior MandelbrotSet := by
  have hne : deriv ((fc c)^[n]) z ≠ 1 := fun e => by rw [e, norm_one] at h1; exact h1.false
  obtain ⟨ζ, h2, h3, h4⟩ := exists_cycle_continuation hz hne
  have hd : ContinuousAt (fun c' => deriv ((fc c')^[n]) (ζ c')) c := by
    have e : (fun c' => deriv ((fc c')^[n]) (ζ c')) = fun c' => iterDeriv n (c', ζ c') := funext fun c' => MLC.Foundations.Form.deriv_iterate_fc c' _ n
    rw [e]
    exact (continuous_iterDeriv n).continuousAt.comp (continuousAt_id.prodMk h3.continuousAt)
  have h5 : ∀ᶠ c' in 𝓝 c, ‖deriv ((fc c')^[n]) (ζ c')‖ < 1 := hd.norm.eventually (gt_mem_nhds (by show ‖deriv ((fc c)^[n]) (ζ c)‖ < 1; rw [h2]; exact h1))
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [h4, h5] with c' h6 h7 using mem_mandelbrot_of_attracting hn h6 h7

/-- **Lemma T at every real `x ∈ M` that is not renormalizable**, with no hypothesis on the cycles: with an attracting cycle `x` is in the interior of `M`, and an indifferent cycle
is `nonempty_parameterRealization_of_indifferent_cycle`. -/
theorem nonempty_parameterRealization_of_not_realRenormalizable (hM : (x : ℂ) ∈ MandelbrotSet) (hren : ¬ RealRenormalizable x) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud) := by
  by_cases hrep : AllCyclesRepelling (x : ℂ)
  · exact nonempty_parameterRealization_of_real_not_renormalizable hM hrep hren bud
  unfold AllCyclesRepelling at hrep
  push Not at hrep
  obtain ⟨n, hn, z, hz, h1⟩ := hrep
  rcases h1.lt_or_eq with h2 | h2
  · exact MLC.Research.nonempty_parameterRealization_of_interior (mem_interior_of_attracting hn hz h2) bud
  · exact nonempty_parameterRealization_of_indifferent_cycle hn hz h2 bud

/-- The definition is not empty: `-2` is not renormalizable. -/
theorem not_realRenormalizable_neg_two : ¬ RealRenormalizable (-2) := by
  rintro ⟨i, b, hi, hb, -, hmaps, hdis⟩
  have h0 : ∀ k, (rq (-2))^[k + 2] 0 = 2 := fun k => by
    induction k with
    | zero => norm_num [rq]
    | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by ring, Function.iterate_succ_apply', ih]; norm_num [rq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 := (hmaps (show (0 : ℝ) ∈ Icc (-b) b from ⟨by linarith, hb.le⟩)).2
  rw [h0] at h1
  refine Set.disjoint_left.1 (hdis 0 1 one_pos (by omega)) ⟨-1, ⟨by linarith, by linarith⟩, rfl⟩ ⟨1, ⟨by linarith, by linarith⟩, ?_⟩
  norm_num [rq]

end

end MLC.Quadratic

import Mlc.Research.RealRaySystem

/-!
# Periodic orbits that separate, for an even unimodal map of an interval

The one-dimensional part of Lemma T at the finitely renormalizable real parameters. `g` is an even map that increases on `[0, B]`; it is `±f^p` on the interval of the last
renormalization (`p = 1` if there is none). `-a` is its fixed point in `(-B, B)`.

* `CoreMap g ψ a B`: what is used of `g`. `ψ` is the inverse branch of `g²` that fixes `-a`; its iterates tend to `-a` (`CoreMap.tendsto_iter`).
* `IsClust g y`: `y` is a limit point of the critical orbit. `CoreMap.exists_clust`: there is one in `(-a, a)`.
* `CoreMap.exists_cyc`: if `g^k(r) = -a`, there are periodic points `t` near `r` with `g^k(t) = ψ^m(t)`; their cycle goes to `-a` and comes back along `ψ`.
* **`CoreMap.good`**: a finite set `P` of cycles with `-a ∈ P` and two points `u < v` of `P`, such that `(-v, -u)` has a limit point of the critical orbit and no point of `P`.

The proof on paper is in 8.1 and 8.3 to 8.5 of `docs/plans/preperiodic_rays.md`.
-/

open Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

variable {g ψ : ℝ → ℝ} {a B : ℝ}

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

lemma uIcc_subset_image {h : ℝ → ℝ} (hc : Continuous h) (s t : ℝ) : uIcc (h s) (h t) ⊆ h '' uIcc s t :=
  intermediate_value_uIcc hc.continuousOn

/-! ## The core -/

/-- **What is used of the map**: `g` is even and increases on `[0, B]`, `-a` is a fixed point, `a < g²(0) < B`, right of `-a` the map `g` moves the points down and on `(-a, 0]` the
map `g²` moves them up; `ψ` is the inverse of `g² : [-a, 0] → [-a, g²(0)]`, extended to the line. -/
structure CoreMap (g ψ : ℝ → ℝ) (a B : ℝ) : Prop where
  cont : Continuous g
  even : ∀ t, g (-t) = g t
  mono : StrictMonoOn g (Icc 0 B)
  apos : 0 < a
  fix : g (-a) = -a
  two : a < g (g 0)
  beta : g (g 0) < B
  bot : -B < g 0
  g_lt : ∀ {t}, -a < t → t < B → g t < t
  lt_sq : ∀ {t}, -a < t → t ≤ 0 → t < g (g t)
  fin : ∀ n, {t | g^[n] t = -a}.Finite
  contψ : Continuous ψ
  monoψ : StrictMono ψ
  psi_mem' : ∀ {t}, t ∈ Icc (-a) (g (g 0)) → ψ t ∈ Icc (-a) 0
  sq_psi : ∀ {t}, t ∈ Icc (-a) (g (g 0)) → g (g (ψ t)) = t

/-- `y` is a limit point of the critical orbit. -/
def IsClust (g : ℝ → ℝ) (y : ℝ) : Prop := ∀ s ∈ 𝓝 y, ∃ᶠ n in atTop, g^[n] 0 ∈ s

lemma exists_clust_of_frequently {p q : ℝ} (h : ∃ᶠ n in atTop, g^[n] 0 ∈ Icc p q) : ∃ y ∈ Icc p q, IsClust g y := by
  obtain ⟨y, hy, h1⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently h
  exact ⟨y, hy, fun s hs => mapClusterPt_iff_frequently.1 h1 s hs⟩

/-- A finite forward invariant set of periodic points in `(-B, B)`. -/
structure Cyc (g : ℝ → ℝ) (B : ℝ) (P : Set ℝ) : Prop where
  fin : P.Finite
  maps : ∀ t ∈ P, g t ∈ P
  per : ∀ t ∈ P, ∃ n, 1 ≤ n ∧ g^[n] t = t
  sub : ∀ t ∈ P, t ∈ Ioo (-B) B

lemma Cyc.union {P Q : Set ℝ} (hP : Cyc g B P) (hQ : Cyc g B Q) : Cyc g B (P ∪ Q) where
  fin := hP.fin.union hQ.fin
  maps t ht := ht.imp (hP.maps t) (hQ.maps t)
  per t ht := ht.elim (hP.per t) (hQ.per t)
  sub t ht := ht.elim (hP.sub t) (hQ.sub t)

/-- `P` is a set of cycles with `-a ∈ P`, and `u, v ∈ P` are such that `(-v, -u)` has a limit point of the critical orbit and no point of `P`. -/
def Good (g : ℝ → ℝ) (B a : ℝ) : Prop :=
  ∃ P u v y, Cyc g B P ∧ -a ∈ P ∧ u ∈ P ∧ v ∈ P ∧ IsClust g y ∧ y ∈ Ioo (-v) (-u) ∧ ∀ t ∈ P, t ∉ Ioo (-v) (-u)

namespace CoreMap

variable (h : CoreMap g ψ a B)
include h

lemma clust_map {y : ℝ} (hy : IsClust g y) : IsClust g (g y) := fun s hs => by
  have h1 := hy _ (h.cont.continuousAt.preimage_mem_nhds hs)
  rw [frequently_atTop] at h1 ⊢
  intro X
  obtain ⟨n, hn, h2⟩ := h1 X
  exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply']; exact h2⟩

lemma clust_iterate {y : ℝ} (hy : IsClust g y) (n : ℕ) : IsClust g (g^[n] y) := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.clust_map ih

lemma g_abs (t : ℝ) : g |t| = g t := by
  rcases abs_choice t with e | e <;> rw [e]
  exact h.even t

/-- `g` increases with `|t|`. -/
lemma lt_of_abs {s t : ℝ} (h1 : |s| < |t|) (h2 : |t| ≤ B) : g s < g t := by
  rw [← h.g_abs s, ← h.g_abs t]
  exact h.mono ⟨abs_nonneg _, h1.le.trans h2⟩ ⟨abs_nonneg _, h2⟩ h1

lemma le_of_abs {s t : ℝ} (h1 : |s| ≤ |t|) (h2 : |t| ≤ B) : g s ≤ g t := by
  rcases h1.eq_or_lt with e | e
  · rw [← h.g_abs s, ← h.g_abs t, e]
  · exact (h.lt_of_abs e h2).le

lemma aB : a < B := h.two.trans h.beta

lemma g_a : g a = -a := by rw [← h.even, h.fix]

lemma iterate_neg_a (n : ℕ) : g^[n] (-a) = -a := Function.iterate_fixed h.fix n

lemma lt_neg_a {t : ℝ} (h1 : -a < t) (h2 : t < a) : g t < -a := by
  rw [← h.g_a]
  have := abs_of_pos h.apos
  exact h.lt_of_abs (by rw [this]; exact abs_lt.2 ⟨h1, h2⟩) (by rw [this]; exact h.aB.le)

lemma low : g 0 < -a := h.lt_neg_a (by linarith [h.apos]) h.apos

lemma gt_neg_a {t : ℝ} (hB : |t| ≤ B) (h1 : t < -a ∨ a < t) : -a < g t := by
  rw [← h.g_a]
  refine h.lt_of_abs ?_ hB
  rw [abs_of_pos h.apos]
  rcases h1 with h1 | h1
  · exact lt_abs.2 (Or.inr (by linarith))
  · exact lt_abs.2 (Or.inl h1)

lemma sq_lt_sq {s t : ℝ} (h1 : -a ≤ s) (h2 : s < t) (h3 : t ≤ 0) : g (g s) < g (g t) := by
  have ha := h.apos
  have hb := h.aB
  have e1 : g t < g s := h.lt_of_abs (by rw [abs_of_nonpos h3, abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  have e2 : g s ≤ -a := by
    rw [← h.g_a]
    exact h.le_of_abs (by rw [abs_of_pos ha, abs_of_neg (by linarith)]; linarith) (by rw [abs_of_pos ha]; exact hb.le)
  have e3 : g 0 ≤ g t := h.le_of_abs (by simp) (by rw [abs_of_nonpos h3]; linarith)
  exact h.lt_of_abs (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith) (by rw [abs_of_neg (by linarith)]; linarith [h.bot])

/-- `g²(0) < -g(0)`. -/
lemma top_lt : g (g 0) < -g 0 := by
  have := h.g_lt (t := -g 0) (by linarith [h.low, h.apos]) (by linarith [h.bot])
  rwa [h.even] at this

lemma abs_le_B {t : ℝ} (ht : t ∈ Icc (g 0) (g (g 0))) : |t| ≤ B := abs_le.2 ⟨by linarith [h.bot, ht.1], by linarith [h.beta, ht.2]⟩

/-- The critical orbit is in `[g(0), g²(0)]`. -/
lemma mem_core {t : ℝ} (ht : t ∈ Icc (g 0) (g (g 0))) : g t ∈ Icc (g 0) (g (g 0)) := by
  refine ⟨h.le_of_abs (by simp) (h.abs_le_B ht), h.le_of_abs ?_ (by rw [abs_of_neg (by linarith [h.low, h.apos])]; linarith [h.bot])⟩
  rw [abs_of_neg (a := g 0) (by linarith [h.low, h.apos])]
  exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2, h.top_lt]⟩

lemma orbit_mem (n : ℕ) : g^[n + 1] 0 ∈ Icc (g 0) (g (g 0)) := by
  induction n with
  | zero => exact ⟨le_rfl, by show g 0 ≤ _; linarith [h.two, h.low, h.apos]⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.mem_core ih

lemma clust_mem {y : ℝ} (hy : IsClust g y) : y ∈ Icc (g 0) (g (g 0)) := by
  by_contra hcon
  obtain ⟨n, hn, h1⟩ := frequently_atTop.1 (hy _ (isClosed_Icc.isOpen_compl.mem_nhds hcon)) 1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact h1 (h.orbit_mem m)

/-- The open interval is invariant. -/
lemma maps_Ioo {t : ℝ} (ht : t ∈ Ioo (-B) B) : g t ∈ Ioo (-B) B := by
  have ha := h.apos
  have h1 : |t| < B := abs_lt.2 ht
  refine ⟨h.bot.trans_le (h.le_of_abs (by simp) h1.le), ?_⟩
  rw [← h.g_abs]
  exact (h.g_lt (by linarith [abs_nonneg t]) h1).trans h1

lemma iterate_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-B) B) (n : ℕ) : g^[n] t ∈ Ioo (-B) B := by
  induction n with
  | zero => exact ht
  | succ n ih => rw [Function.iterate_succ_apply']; exact h.maps_Ioo ih

lemma iterate_abs_le {t : ℝ} (ht : t ∈ Ioo (-B) B) (n : ℕ) : |g^[n] t| ≤ B := (abs_lt.2 (h.iterate_mem_Ioo ht n)).le

/-! ### The inverse branch -/

lemma psi_nonpos {t : ℝ} (ht : t ∈ Icc (-a) (g (g 0))) : ψ t ≤ 0 := (h.psi_mem' ht).2

lemma psi_ge {t : ℝ} (ht : t ∈ Icc (-a) (g (g 0))) : -a ≤ ψ t := (h.psi_mem' ht).1

lemma g_psi_le {t : ℝ} (ht : t ∈ Icc (-a) (g (g 0))) : g (ψ t) ≤ -a := by
  have ha := h.apos
  rw [← h.g_a]
  refine h.le_of_abs ?_ (by rw [abs_of_pos ha]; exact h.aB.le)
  rw [abs_of_pos ha]
  exact abs_le.2 ⟨h.psi_ge ht, by linarith [h.psi_nonpos ht]⟩

lemma psi_mem {t : ℝ} (ht : t ∈ Icc (-a) (g (g 0))) : ψ t ∈ Icc (-a) (g (g 0)) :=
  ⟨h.psi_ge ht, (h.psi_nonpos ht).trans (by linarith [h.two, h.apos])⟩

lemma neg_a_mem : -a ∈ Icc (-a) (g (g 0)) := ⟨le_rfl, by linarith [h.two, h.apos]⟩

lemma a_mem : a ∈ Icc (-a) (g (g 0)) := ⟨by linarith [h.apos], h.two.le⟩

lemma psi_neg_a : ψ (-a) = -a := by
  refine le_antisymm ?_ (h.psi_ge h.neg_a_mem)
  by_contra hcon
  have := h.lt_sq (not_le.1 hcon) (h.psi_nonpos h.neg_a_mem)
  rw [h.sq_psi h.neg_a_mem] at this
  linarith

lemma psi_gt {t : ℝ} (h1 : -a < t) : -a < ψ t := by
  have := h.monoψ h1
  rwa [h.psi_neg_a] at this

lemma psi_lt {t : ℝ} (h1 : -a < t) (h2 : t ≤ g (g 0)) : ψ t < t := by
  have := h.lt_sq (h.psi_gt h1) (h.psi_nonpos ⟨h1.le, h2⟩)
  rwa [h.sq_psi ⟨h1.le, h2⟩] at this

lemma iter_mem {t : ℝ} (ht : t ∈ Icc (-a) (g (g 0))) (m : ℕ) : ψ^[m] t ∈ Icc (-a) (g (g 0)) := by
  induction m with
  | zero => exact ht
  | succ m ih => rw [Function.iterate_succ_apply']; exact h.psi_mem ih

lemma iter_gt {t : ℝ} (h1 : -a < t) (m : ℕ) : -a < ψ^[m] t := by
  induction m with
  | zero => exact h1
  | succ m ih => rw [Function.iterate_succ_apply']; exact h.psi_gt ih

lemma iter_succ_le {t : ℝ} (h1 : -a < t) (h2 : t ≤ g (g 0)) (m : ℕ) : ψ^[m + 1] t ≤ ψ^[m] t := by
  rw [Function.iterate_succ_apply']; exact (h.psi_lt (h.iter_gt h1 m) (h.iter_mem ⟨h1.le, h2⟩ m).2).le

/-- For `m ≥ 1` the point `ψ^m(t)` is at most `ψ(t)`. -/
lemma iter_le_psi {t : ℝ} (h1 : -a < t) (h2 : t ≤ g (g 0)) {m : ℕ} (hm : 1 ≤ m) : ψ^[m] t ≤ ψ t :=
  antitone_nat_of_succ_le (f := fun m => ψ^[m] t) (h.iter_succ_le h1 h2) hm

/-- **The iterates of the inverse branch tend to `-a`.** -/
lemma tendsto_iter {t : ℝ} (h1 : -a < t) (h2 : t ≤ g (g 0)) : Tendsto (fun m => ψ^[m] t) atTop (𝓝 (-a)) := by
  obtain ⟨L, hL, h3, h4⟩ := exists_fixed_of_antitone h.contψ (h.iter_mem ⟨h1.le, h2⟩) (h.iter_succ_le h1 h2)
  rcases hL.1.eq_or_lt with e | e
  · rwa [← e] at h3
  · exact absurd h4 (h.psi_lt e hL.2).ne

/-! ### The limit points of the critical orbit -/

/-- **The climb.** The iterates of `f²` of a point near `-a`, on the right, pass `[s, f²(s))`. -/
lemma climb {s t : ℝ} (hs2 : s ≤ 0) (ht1 : -a < t) (ht2 : t < g (g s)) : ∃ n, g^[n] t ∈ Ico s (g (g s)) := by
  classical
  rcases le_or_gt s t with h1 | h1
  · exact ⟨0, h1, ht2⟩
  set G : ℝ → ℝ := g^[2] with hg
  have hgs : ∀ u, G u = g (g u) := fun u => rfl
  have hex : ∃ n, s ≤ G^[n] t := by
    by_contra hcon
    push Not at hcon
    have key : ∀ n, t ≤ G^[n] t → G^[n] t ≤ G^[n + 1] t := fun n h4 => by
      rw [Function.iterate_succ_apply', hgs]; exact (h.lt_sq (by linarith) ((hcon n).le.trans hs2)).le
    have h3 : ∀ n, t ≤ G^[n] t := fun n => by
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact ih.trans (key n ih)
    obtain ⟨L, hL, e⟩ := exists_fixed_of_monotone (h.cont.iterate 2) (p := t) (q := s) (t := t) (fun n => ⟨h3 n, (hcon n).le⟩) fun n => key n (h3 n)
    exact absurd e (h.lt_sq (by linarith [hL.1]) (hL.2.trans hs2)).ne'
  obtain ⟨h2, h3⟩ : s ≤ G^[Nat.find hex] t ∧ ∀ m < Nat.find hex, G^[m] t < s := ⟨Nat.find_spec hex, fun m hm => not_le.1 (Nat.find_min hex hm)⟩
  set n := Nat.find hex
  have hge : ∀ m ≤ n, -a < G^[m] t := fun m => by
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
    show G^[n] t < _
    rw [hm, Function.iterate_succ_apply', hgs]
    exact h.sq_lt_sq (hge m (by omega)).le (h3 m (by omega)) hs2

/-- **The descent.** A limit point `t ≥ a` falls on `-a`, if no limit point is in `(a, q)`, and `f` maps the limit points `≥ q` to points `≥ a`. -/
lemma descend {q : ℝ} (hq : ∀ s, IsClust g s → a < s → s < q → False) (hq' : ∀ s, IsClust g s → a < s → q ≤ s → a ≤ g s) {t : ℝ} (ht : IsClust g t)
    (hta : a ≤ t) : ∃ n, g^[n] t = -a := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n, a ≤ g^[n] t := fun n => by
    induction n with
    | zero => exact hta
    | succ n ih =>
      have h1 : g^[n] t ≠ a := fun e => hcon (n + 1) (by rw [Function.iterate_succ_apply', e, h.g_a])
      have h2 := lt_of_le_of_ne ih h1.symm
      rw [Function.iterate_succ_apply']
      exact hq' _ (h.clust_iterate ht n) h2 (not_lt.1 (hq _ (h.clust_iterate ht n) h2))
  have h3 : ∀ n, g^[n] t ∈ Icc a (g (g 0)) := fun n => ⟨key n, (h.clust_mem (h.clust_iterate ht n)).2⟩
  have := h.apos
  obtain ⟨L, hL, -, e⟩ := exists_fixed_of_antitone (h.cont) h3 fun n => by
    rw [Function.iterate_succ_apply']; exact (h.g_lt (by linarith [key n]) ((h3 n).2.trans_lt h.beta)).le
  exact absurd e (h.g_lt (by linarith [hL.1]) (hL.2.trans_lt h.beta)).ne

lemma e_bounds : -a < ψ a ∧ ψ a ≤ 0 := ⟨h.psi_gt (by linarith [h.apos]), h.psi_nonpos h.a_mem⟩

/-- **There is a limit point in `(-a, a)`.** -/
theorem exists_clust (hne : ∀ n, g^[n] 0 ≠ -a) : ∃ y, IsClust g y ∧ -a < y ∧ y < a := by
  by_contra hcon
  have H : ∀ y, IsClust g y → -a < y → a ≤ y := fun y hy h1 => by
    by_contra h2; exact hcon ⟨y, hy, h1, not_le.1 h2⟩
  have ha := h.apos
  -- every limit point falls on `-a`
  have hland : ∀ y, IsClust g y → ∃ n, g^[n] y = -a := fun y hy => by
    have h1 : ∀ s, IsClust g s → a ≤ s → ∃ n, g^[n] s = -a := fun s hs hsa =>
      h.descend (q := a) (fun _ _ h2 h3 => by linarith) (fun s hs h2 _ => H _ (h.clust_map hs) (h.gt_neg_a (h.abs_le_B (h.clust_mem hs)) (Or.inr h2))) hs hsa
    rcases lt_trichotomy y (-a) with h2 | h2 | h2
    · obtain ⟨n, hn⟩ := h1 _ (h.clust_map hy) (H _ (h.clust_map hy) (h.gt_neg_a (h.abs_le_B (h.clust_mem hy)) (Or.inl h2)))
      exact ⟨n + 1, hn⟩
    · exact ⟨0, h2⟩
    · exact h1 y hy (H y hy h2)
  obtain ⟨y, -, hy⟩ := exists_clust_of_frequently (g := g) (p := g 0) (q := g (g 0)) (Eventually.frequently (eventually_atTop.2 ⟨1, fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h.orbit_mem m⟩))
  obtain ⟨n, hn⟩ := hland y hy
  have hca : IsClust g (-a) := hn ▸ h.clust_iterate hy n
  obtain ⟨he1, he2⟩ := h.e_bounds
  set e := ψ a with he
  have hge : g (g e) = a := h.sq_psi h.a_mem
  have hemem : e ∈ Icc (-a) (g (g 0)) := h.psi_mem h.a_mem
  set s := ψ e with hs
  have hs1 : -a < s := h.psi_gt he1
  have hgs : g (g s) = e := h.sq_psi hemem
  -- the orbit passes `[ψ(e), e)` infinitely often
  have hfr : ∃ᶠ n in atTop, g^[n] 0 ∈ Icc s e := by
    have hV : {t | t < e ∧ g t < e} ∈ 𝓝 (-a) :=
      ((isOpen_Iio (a := e)).inter ((isOpen_Iio (a := e)).preimage (h.cont))).mem_nhds ⟨he1, by show g (-a) < e; rw [h.fix]; exact he1⟩
    rw [frequently_atTop]
    intro X
    obtain ⟨n, hn, h1, h2⟩ := frequently_atTop.1 (hca _ hV) X
    obtain ⟨m, hm, h3, h4⟩ : ∃ m, X ≤ m ∧ -a < g^[m] 0 ∧ g^[m] 0 < e := by
      rcases lt_or_gt_of_ne (hne n) with h3 | h3
      · exact ⟨n + 1, by omega, by rw [Function.iterate_succ_apply']; exact h.gt_neg_a (h.iterate_abs_le ⟨by linarith [h.aB], by linarith [h.aB]⟩ n) (Or.inl h3), by rw [Function.iterate_succ_apply']; exact h2⟩
      · exact ⟨n, hn, h3, h1⟩
    obtain ⟨k, hk⟩ := h.climb (h.psi_nonpos hemem) h3 (by rw [hgs]; exact h4)
    rw [hgs, ← Function.iterate_add_apply] at hk
    exact ⟨k + m, by omega, hk.1, hk.2.le⟩
  obtain ⟨w, hw, hw'⟩ := exists_clust_of_frequently hfr
  linarith [H w hw' (by linarith [hw.1]), hw.2]

/-! ### The periodic points -/

/-- **Periodic points near a point that falls on `-a`.** -/
lemma exists_cyc (M : ℕ) {k : ℕ} {r w : ℝ} (hr : -a < r ∧ r ≤ g (g 0)) (hw : -a < w ∧ w ≤ g (g 0)) (hkr : g^[k] r = -a) (hkw : -a < g^[k] w) :
    ∃ m t, M ≤ m ∧ Btw t r w ∧ g^[k] t = ψ^[m] t := by
  obtain ⟨m, hm1, hm⟩ := ((eventually_ge_atTop M).and ((h.tendsto_iter hw.1 hw.2).eventually (gt_mem_nhds hkw))).exists
  have hc : Continuous fun t => g^[k] t - ψ^[m] t := (h.cont.iterate k).sub ((h.contψ).iterate m)
  have h1 : g^[k] r - ψ^[m] r < 0 := by rw [hkr]; linarith [h.iter_gt hr.1 m]
  have h2 : 0 < g^[k] w - ψ^[m] w := by linarith
  obtain ⟨t, ht, e⟩ := uIcc_subset_image hc r w (mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩))
  have e' : g^[k] t - ψ^[m] t = 0 := e
  have n1 : t ≠ r := fun e1 => by rw [e1] at e'; linarith
  have n2 : t ≠ w := fun e1 => by rw [e1] at e'; linarith
  refine ⟨m, t, hm1, ?_, by linarith⟩
  rcases mem_uIcc.1 ht with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨lt_of_le_of_ne h3 n1.symm, lt_of_le_of_ne h4 n2⟩
  · exact Or.inr ⟨lt_of_le_of_ne h3 n2.symm, lt_of_le_of_ne h4 n1⟩

/-- `f²` undoes the inverse branch. -/
lemma iterate_psi {t : ℝ} (ht : t ∈ Icc (-a) (g (g 0))) (i j : ℕ) : g^[2 * i] (ψ^[i + j] t) = ψ^[j] t := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, Function.iterate_add_apply, show i + 1 + j = i + j + 1 by ring, Function.iterate_succ_apply' ψ]
    show g^[2 * i] (g (g (ψ _))) = _
    rw [h.sq_psi (h.iter_mem ht _), ih]

variable {k m : ℕ} {t : ℝ}

/-- The points `ψ^i(t)`, `i ≤ m`, are in the cycle. -/
lemma psi_mem_orbit (ht : t ∈ Icc (-a) (g (g 0))) (e : g^[k] t = ψ^[m] t) {i : ℕ} (hi : i ≤ m) :
    ψ^[i] t ∈ range fun n => g^[n] t := by
  refine ⟨2 * (m - i) + k, ?_⟩
  show g^[2 * (m - i) + k] t = _
  rw [Function.iterate_add_apply, e]
  have := h.iterate_psi ht (m - i) i
  rwa [Nat.sub_add_cancel hi] at this

/-- **The points of the cycle**: the first `k` ones, and points `≤ ψ(t)`. -/
lemma orbit_cases (h1 : -a < t) (h2 : t ≤ g (g 0)) (hk : 1 ≤ k) (hm : 1 ≤ m) (e : g^[k] t = ψ^[m] t) (n : ℕ) :
    (∃ i < k, g^[n] t = g^[i] t) ∨ g^[n] t ≤ ψ t := by
  have ht : t ∈ Icc (-a) (g (g 0)) := ⟨h1.le, h2⟩
  suffices H : (∃ i < k, g^[n] t = g^[i] t) ∨ (∃ j, 1 ≤ j ∧ g^[n] t = ψ^[j] t) ∨ ∃ j, 1 ≤ j ∧ g^[n] t = g (ψ^[j] t) by
    rcases H with H | ⟨j, hj, e1⟩ | ⟨j, hj, e1⟩
    · exact Or.inl H
    · exact Or.inr (e1 ▸ h.iter_le_psi h1 h2 hj)
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      refine Or.inr (e1 ▸ ?_)
      rw [Function.iterate_succ_apply']
      exact (h.g_psi_le (h.iter_mem ht i)).trans (h.psi_ge ht)
  induction n with
  | zero => exact Or.inl ⟨0, by omega, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ⟨i, hi, e1⟩ | ⟨j, hj, e1⟩ | ⟨j, hj, e1⟩
    · rw [e1, ← Function.iterate_succ_apply' g]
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
lemma cyc_orbit (h1 : -a < t) (h2 : t ≤ g (g 0)) (hk : 1 ≤ k) (e : g^[k] t = ψ^[m] t) : Cyc g B (range fun n => g^[n] t) := by
  have hper : g^[2 * m + k] t = t := by
    rw [Function.iterate_add_apply, e]
    simpa using h.iterate_psi ⟨h1.le, h2⟩ m 0
  have hp : 0 < 2 * m + k := by omega
  have hP : Function.IsPeriodicPt g (2 * m + k) t := hper
  refine ⟨((finite_Iio (2 * m + k)).image fun n => g^[n] t).subset ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n % (2 * m + k), Nat.mod_lt _ hp, hP.iterate_mod_apply n⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, Function.iterate_succ_apply' _ _ _⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨2 * m + k, hp, hP.apply_iterate n⟩
  · rintro _ ⟨n, rfl⟩
    exact h.iterate_mem_Ioo ⟨by linarith [h.aB], h2.trans_lt h.beta⟩ n

lemma cyc_a : Cyc g B {-a} where
  fin := finite_singleton _
  maps t ht := by rw [mem_singleton_iff] at *; rw [ht, h.fix]
  per t ht := by rw [mem_singleton_iff] at ht; exact ⟨1, le_rfl, by rw [ht, Function.iterate_one, h.fix]⟩
  sub t ht := by rw [mem_singleton_iff] at ht; rw [ht]; exact ⟨by linarith [h.aB], by linarith [h.aB, h.apos]⟩

/-! ### The two cases -/

/-- A periodic point as near to `a` as we like, on the left. -/
lemma exists_cyc_a (M : ℕ) {S : Set ℝ} (hS : S ∈ 𝓝 a) : ∃ m t, M ≤ m ∧ t ∈ S ∧ 0 < t ∧ t < a ∧ g^[2] t = ψ^[m] t := by
  have ha := h.apos
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (inter_mem hS (lt_mem_nhds ha)) (exists_lt a)
  have hw : (l + a) / 2 ∈ S ∩ Ioi 0 := hsub ⟨by linarith, by linarith⟩
  have hw0 : 0 < (l + a) / 2 := hw.2
  have h2 := h.two
  obtain ⟨m, t, hm, ht, e⟩ := h.exists_cyc M (k := 2) (r := a) (w := (l + a) / 2) ⟨by linarith, h2.le⟩ ⟨by linarith, by linarith⟩
    (by show g (g a) = -a; rw [h.g_a, h.fix]) (h.gt_neg_a (h.iterate_abs_le (t := (l + a) / 2) ⟨by linarith [h.aB], by linarith [h.aB]⟩ 1)
      (Or.inl (h.lt_neg_a (by linarith) (by linarith))))
  rcases ht with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · linarith
  · have := hsub ⟨by linarith, h4.le⟩
    exact ⟨m, t, hm, this.1, this.2, h4, e⟩

/-- The points of the cycle of the last lemma. -/
lemma orbit_two (h1 : 0 < t) (h2 : t < a) (hm : 1 ≤ m) (e : g^[2] t = ψ^[m] t) {s : ℝ} (hs : s ∈ (range fun n => g^[n] t) ∪ {-a}) :
    s = t ∨ s ≤ 0 := by
  have ha := h.apos
  rcases hs with ⟨n, rfl⟩ | hs
  · rcases h.orbit_cases (by linarith) (by linarith [h.two]) one_le_two hm e n with ⟨i, hi, e1⟩ | h3
    · interval_cases i
      · exact Or.inl e1
      · refine Or.inr (e1.le.trans ?_)
        rw [Function.iterate_one]
        linarith [h.lt_neg_a (by linarith) h2]
    · exact Or.inr (h3.trans (h.psi_nonpos ⟨by linarith, by linarith [h.two]⟩))
  · rw [mem_singleton_iff] at hs
    exact Or.inr (by linarith)

/-- **Case 1a**: a limit point in `(-ψ(a), a)`. -/
lemma good_inner {y : ℝ} (hy : IsClust g y) (h1 : -ψ a < y) (h2 : y < a) : Good g B a := by
  have ha := h.apos
  have h3 := h.two
  obtain ⟨i, hi, hi1⟩ := ((eventually_ge_atTop 1).and ((h.tendsto_iter (t := a) (by linarith) h3.le).eventually (gt_mem_nhds (show -a < -y by linarith)))).exists
  have hia := h.iter_gt (t := a) (by linarith) i
  have hS : {t | -y < ψ t ∧ -ψ^[i] t < t} ∈ 𝓝 a :=
    ((isOpen_lt continuous_const (h.contψ)).inter (isOpen_lt ((h.contψ).iterate i).neg continuous_id)).mem_nhds
      ⟨by show -y < ψ a; linarith, by show -ψ^[i] a < a; linarith⟩
  obtain ⟨m, t, hm, ⟨h4, h5⟩, h6, h7, e⟩ := h.exists_cyc_a i hS
  have ht : t ∈ Icc (-a) (g (g 0)) := ⟨by linarith, by linarith⟩
  refine ⟨_, ψ^[i] t, ψ t, y, (h.cyc_orbit (by linarith) ht.2 one_le_two e).union h.cyc_a, Or.inr rfl,
    Or.inl (h.psi_mem_orbit ht e hm), Or.inl (h.psi_mem_orbit (i := 1) ht e (hi.trans hm)), hy, ⟨by linarith, ?_⟩, ?_⟩
  · linarith [h.monoψ.iterate i h7]
  · rintro s hs ⟨h8, h9⟩
    rcases h.orbit_two h6 h7 (hi.trans hm) e hs with rfl | h10
    · linarith
    · linarith [h.psi_nonpos ht]

/-- **Case 1b**: a limit point in `(a, -f(ψ(a)))`. -/
lemma good_outer {y : ℝ} (hy : IsClust g y) (h1 : a < y) (h2 : y < -g (ψ a)) : Good g B a := by
  have ha := h.apos
  have h3 := h.two
  have hS : {t | g (ψ t) < -y} ∈ 𝓝 a :=
    (isOpen_lt ((h.cont).comp (h.contψ)) continuous_const).mem_nhds (by show g (ψ a) < -y; linarith)
  obtain ⟨m, t, hm, h4, h6, h7, e⟩ := h.exists_cyc_a 1 hS
  have h4' : g (ψ t) < -y := h4
  have ht : t ∈ Icc (-a) (g (g 0)) := ⟨by linarith, by linarith⟩
  have hC := h.cyc_orbit (by linarith) ht.2 one_le_two e
  refine ⟨_, g (ψ t), -a, y, hC.union h.cyc_a, Or.inr rfl, Or.inl (hC.maps _ (h.psi_mem_orbit (i := 1) ht e hm)), Or.inr rfl, hy,
    ⟨by linarith, by linarith⟩, ?_⟩
  rintro s hs ⟨h8, h9⟩
  rcases h.orbit_two h6 h7 hm e hs with rfl | h10 <;> linarith

/-- **Periodic points on a given side of a point `r ∈ (-a, a)` that falls on `-a`**, as near as we like. -/
lemma exists_cyc_side {n : ℕ} {r w₀ : ℝ} (hr : -a < r ∧ r < a) (hw₀ : -a < w₀ ∧ w₀ < a) (hne : r ≠ w₀) (hrn : g^[n] r = -a) :
    ∃ k m t, 1 ≤ k ∧ k ≤ n + 1 ∧ 1 ≤ m ∧ Btw t r w₀ ∧ g^[k] t = ψ^[m] t := by
  have h3 := h.two
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun e => by rw [e] at hrn; exact hr.1.ne' hrn
  -- a point between `r` and `w₀` that does not fall on `-a` after `n` steps
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ Ioo (min r w₀) (max r w₀), g^[n] w ≠ -a := by
    obtain ⟨w, hw, h4⟩ := (Ioo_infinite (min_lt_max.2 hne)).exists_notMem_finite (h.fin n)
    exact ⟨w, hw, h4⟩
  have hwa : -a < w ∧ w < a := ⟨(lt_min hr.1 hw₀.1).trans hw.1, hw.2.trans (max_lt hr.2 hw₀.2)⟩
  obtain ⟨k, hk1, hk2, hkr, hkw⟩ : ∃ k, 1 ≤ k ∧ k ≤ n + 1 ∧ g^[k] r = -a ∧ -a < g^[k] w := by
    rcases lt_or_gt_of_ne hwn with h4 | h4
    · exact ⟨n + 1, by omega, le_rfl, by rw [Function.iterate_succ_apply', hrn, h.fix],
        by rw [Function.iterate_succ_apply']; exact h.gt_neg_a (h.iterate_abs_le ⟨by linarith [h.aB], by linarith [h.aB]⟩ n) (Or.inl h4)⟩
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
lemma good_center {y : ℝ} (hy : IsClust g y) (h1 : ψ a ≤ y) (h2 : y ≤ -ψ a) (hy0 : y ≠ 0) {n : ℕ} (hn : g^[n] y = -a) : Good g B a := by
  have ha := h.apos
  have h3 := h.two
  obtain ⟨he1, he2⟩ := h.e_bounds
  have hyr : -a < -y ∧ -y < a := ⟨by linarith, by linarith⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun e => by
    rw [e, Function.iterate_zero_apply] at hn; linarith
  have hneg : ∀ i, 1 ≤ i → g^[i] (-y) = g^[i] y := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h.even]
  -- the first points of the orbit of `-y` are not `y`
  have hav : ∀ i, g^[i] (-y) ≠ y := fun i => by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · intro e
      rw [Function.iterate_zero_apply] at e
      exact hy0 (by linarith)
    · intro e
      rw [hneg i hi] at e
      have h4 : g^[i * n] y = y := (show Function.IsPeriodicPt g i y from e).mul_const n
      obtain ⟨l, hl⟩ : ∃ l, i * n = l + n := ⟨i * n - n, by have := Nat.le_mul_of_pos_left n hi; omega⟩
      rw [hl, Function.iterate_add_apply, hn, h.iterate_neg_a] at h4
      linarith
  have hpsi : ψ (-y) < y := by
    rcases le_or_gt 0 y with h4 | h4
    · exact (h.psi_nonpos ⟨by linarith, by linarith⟩).trans_lt (lt_of_le_of_ne h4 hy0.symm)
    · by_contra hcon
      have h5 : -y ∈ Icc (-a) (g (g 0)) := ⟨by linarith, by linarith⟩
      have h6 : g (g y) ≤ g (g (ψ (-y))) := by
        rcases (not_lt.1 hcon).eq_or_lt with e | e
        · rw [← e]
        · exact (h.sq_lt_sq (by linarith) e (h.psi_nonpos h5)).le
      have h7 : a ≤ g (g y) := by
        have h8 := h.sq_psi h.a_mem
        rcases h1.eq_or_lt with e | e
        · rw [← e, h8]
        · have := h.sq_lt_sq he1.le e h4.le
          linarith
      rw [h.sq_psi h5] at h6
      linarith
  -- a neighbourhood
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (-y, y), (∀ i ∈ Finset.range (n + 1), g^[i] q.1 ≠ q.2) ∧ ψ q.1 < q.2 ∧ -a < q.2 := by
    refine ((Finset.eventually_all _).2 fun i _ => ?_).and (.and ?_ ?_)
    · exact (isOpen_ne_fun ((h.cont.iterate i).comp continuous_fst) continuous_snd).mem_nhds (hav i)
    · exact (isOpen_lt ((h.contψ).comp continuous_fst) continuous_snd).mem_nhds hpsi
    · exact (isOpen_lt continuous_const continuous_snd).mem_nhds (show -a < y by linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (show 0 < min ε (min (a - y) (a + y)) from lt_min hε (lt_min (by linarith) (by linarith)))
  have d1 : δ < ε := hδ.trans_le (min_le_left _ _)
  have d2 : δ < a - y := hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : δ < a + y := hδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrn : g^[n] (-y) = -a := by rw [hneg n hn1, hn]
  -- a cycle near `-y` misses the points near `y`
  have key : ∀ {k m : ℕ} {t : ℝ}, 1 ≤ k → k ≤ n + 1 → 1 ≤ m → -y - δ < t → t < -y + δ → g^[k] t = ψ^[m] t →
      Cyc g B (range fun n => g^[n] t) ∧ ∀ s ∈ range fun n => g^[n] t, s ∉ Ioo (y - δ) (y + δ) := by
    intro k m t hk1 hk2 hm h4 h5 e
    have h6 : -a < t := by linarith
    have h7 : t ≤ g (g 0) := by linarith
    refine ⟨h.cyc_orbit h6 h7 hk1 e, ?_⟩
    rintro _ ⟨i, rfl⟩ ⟨h8, h9⟩
    obtain ⟨b1, b2, -⟩ := hball (y := (t, g^[i] t)) (by
      rw [Prod.dist_eq]
      exact max_lt ((abs_lt.2 ⟨by linarith, by linarith⟩ : |t - -y| < δ).trans d1) ((abs_lt.2 ⟨by linarith, by linarith⟩ : |g^[i] t - y| < δ).trans d1))
    rcases h.orbit_cases h6 h7 hk1 hm e i with ⟨l, hl, e1⟩ | h10
    · exact b1 l (Finset.mem_range.2 (by omega)) e1.symm
    · exact absurd b2 (not_lt.2 h10)
  obtain ⟨k₁, m₁, t₁, hk₁, hk₁', hm₁, ht₁, e₁⟩ := h.exists_cyc_side (w₀ := -y - δ) hyr ⟨by linarith, by linarith⟩ (by linarith [hδ0] |> fun h : -y - δ < -y => h.ne') hrn
  obtain ⟨k₂, m₂, t₂, hk₂, hk₂', hm₂, ht₂, e₂⟩ := h.exists_cyc_side (w₀ := -y + δ) hyr ⟨by linarith, by linarith⟩ (by linarith [hδ0] |> fun h : -y < -y + δ => h.ne) hrn
  have u1 : -y - δ < t₁ ∧ t₁ < -y := by rcases ht₁ with ⟨h4, h5⟩ | h4 <;> [constructor <;> linarith; exact h4]
  have u2 : -y < t₂ ∧ t₂ < -y + δ := by rcases ht₂ with h4 | ⟨h4, h5⟩ <;> [exact h4; constructor <;> linarith]
  obtain ⟨c1, g1⟩ := key hk₁ hk₁' hm₁ u1.1 (by linarith) e₁
  obtain ⟨c2, g2⟩ := key hk₂ hk₂' hm₂ (by linarith) u2.2 e₂
  refine ⟨_, t₁, t₂, y, (c1.union c2).union h.cyc_a, Or.inr rfl, Or.inl (Or.inl ⟨0, rfl⟩), Or.inl (Or.inr ⟨0, rfl⟩), hy, ⟨by linarith, by linarith⟩, ?_⟩
  rintro s ((hs | hs) | hs) ⟨h4, h5⟩
  · exact g1 s hs ⟨by linarith, by linarith⟩
  · exact g2 s hs ⟨by linarith, by linarith⟩
  · rw [mem_singleton_iff] at hs
    linarith

/-- **A good set of real cycles always exists**, if the critical orbit does not fall on `-a`. -/
theorem good (hne : ∀ n, g^[n] 0 ≠ -a) : Good g B a := by
  have ha := h.apos
  obtain ⟨he1, he2⟩ := h.e_bounds
  have hge : g (g (ψ a)) = a := h.sq_psi h.a_mem
  -- a limit point in `[ψ(a), a)`
  obtain ⟨y, hy, h1, h2⟩ : ∃ y, IsClust g y ∧ ψ a ≤ y ∧ y < a := by
    obtain ⟨y, hy, h1, h2⟩ := h.exists_clust hne
    obtain ⟨n, hn⟩ := h.climb he2 h1 (by rw [hge]; exact h2)
    rw [hge] at hn
    exact ⟨_, h.clust_iterate hy n, hn.1, hn.2⟩
  rcases lt_or_ge (-ψ a) y with h3 | h3
  · exact h.good_inner hy h3 h2
  by_cases h4 : ∃ s, IsClust g s ∧ a < s ∧ s < -g (ψ a)
  · obtain ⟨s, hs, h5, h6⟩ := h4
    exact h.good_outer hs h5 h6
  push Not at h4
  have h5 : g (ψ a) ≤ -a := h.g_psi_le h.a_mem
  -- `f` maps the points right of `-f(ψ(a))` right of `a`
  have h6 : a ≤ g (g y) := by
    have h7 : g y ≤ g (ψ a) := h.le_of_abs (by rw [abs_of_nonpos he2]; exact abs_le.2 ⟨by linarith, h3⟩) (by rw [abs_of_nonpos he2]; linarith [h.aB])
    have h8 : g (g (ψ a)) ≤ g (g y) :=
      h.le_of_abs (by rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith) (h.abs_le_B (h.clust_mem (h.clust_map hy)))
    linarith
  obtain ⟨n, hn⟩ := h.descend (q := -g (ψ a)) (fun s hs h7 h8 => absurd (h4 s hs h7) (not_le.2 h8)) (fun s hs h7 h8 => by
    rw [← hge]
    exact h.le_of_abs (by rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]; exact h8) (h.abs_le_B (h.clust_mem hs))) (h.clust_map (h.clust_map hy)) h6
  refine h.good_center hy h1 h3 (fun e => hne (n + 2) (by rw [Function.iterate_add_apply]; rw [e] at hn; exact hn)) (n := n + 2) ?_
  rw [Function.iterate_add_apply]; exact hn

end CoreMap

end

end MLC.Quadratic

import Mlc.Research.ItineraryCell

/-!
# Every Misiurewicz parameter with a rational ray is good

Let `0` be not periodic for `f_c`, and let a ray `θ`, periodic after finitely many doublings, land at `c`. Then `c` is a good parameter, so Lemma T
holds at `c`. No Hubbard tree, no metric and no local connectivity of `K_c` is used; see `docs/plans/misiurewicz_itineraries.md`.

* `RayAtValue.exists_family`: finitely many marked periodic rays, with pairs that separate every node (`Family`).
* `Family.exists_pair`: in a sector between consecutive rays of a periodic point there is one pair such that all the angles `2^n θ` of the sector are
  between its two rays.
* `Family.exists_sectorCell`: these pairs form a `SectorCell`.
* **`RayAtValue.goodParam`**, **`RayAtValue.nonempty_parameterRealization`**.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

open Itin

noncomputable section

variable {c : ℂ} {θ : ℝ} {k p : ℕ}

/-- The marked rays `η_i`, `i < n`, of period `Q`: the pull-backs of `η_i` and of an angle `t` with the same itinerary separate every node. -/
structure Family (θ : ℝ) (Q n : ℕ) (ηs : ℕ → ℝ) : Prop where
  hQ : 1 ≤ Q
  per : ∀ i < n, Cong (2 ^ Q * ηs i) (ηs i)
  node : ∀ x y, IsNode θ x y → ∃ i < n, ∃ t : ℝ, Cong (2 ^ Q * t) t ∧ Same θ (ηs i) t ∧ (∀ j : ℕ, ¬ Same θ (ηs i) (2 ^ j * θ)) ∧
    ∀ F : Finset ℝ, ∃ (w : List ℤ) (m : ℤ), G θ w (ηs i) + m ∈ Ioo x y ∧ G θ w t + m ∈ Ioo y (x + 1) ∧ ∀ f ∈ F, ¬ Same θ (G θ w (ηs i)) f

/-- **The marked rays**: one for each node, and the ray `2^k θ`. -/
theorem RayAtValue.exists_family (H : RayAtValue c θ k p) : ∃ (Q n : ℕ) (ηs : ℕ → ℝ), Family θ Q (n + 1) ηs ∧ ηs n = 2 ^ k * θ := by
  classical
  obtain ⟨N, xs, ys, hnode, hrep⟩ := exists_reps H.prep
  choose t₁ t₂ q hq h1 h2 h3 h4 h5 using fun a => exists_node_pairs H.prep (hnode a)
  have hdvd : ∀ {x : ℝ} {r s : ℕ}, r ∣ s → Cong (2 ^ r * x) x → Cong (2 ^ s * x) x := by
    rintro x r _ ⟨l, rfl⟩ h; exact h.per_pow l
  have hqd : ∀ a, q a ∣ p * ∏ a, q a := fun a => (Finset.dvd_prod_of_mem q (Finset.mem_univ a)).mul_left p
  refine ⟨p * ∏ a, q a, N, fun i => if h : i < N then t₁ ⟨i, h⟩ else 2 ^ k * θ,
    ⟨Nat.mul_pos H.hp (Finset.prod_pos fun a _ => hq a), fun i _ => ?_, fun x y hxy => ?_⟩, by simp⟩
  · by_cases h : i < N
    · simp only [h, dite_true]; exact hdvd (hqd _) (h1 _)
    · simp only [h, dite_false]; exact hdvd (Dvd.intro _ rfl) H.per
  · obtain ⟨a, i, rfl, rfl⟩ := hrep x y hxy
    refine ⟨a, by omega, t₂ a, hdvd (hqd _) (h2 a), ?_⟩
    simp only [a.isLt, dite_true]
    refine ⟨h3 a, h4 a, fun F => ?_⟩
    obtain ⟨w, m, g1, g2, g3⟩ := h5 a F
    refine ⟨w, m + i, ⟨?_, ?_⟩, ⟨?_, ?_⟩, g3⟩ <;> push_cast <;> linarith [g1.1, g1.2, g2.1, g2.2]

/-- Periodic angles are dense. -/
lemma exists_periodic_between {x y : ℝ} (h : x < y) : ∃ t ∈ Ioo x y, ∃ q ≥ 1, Cong (2 ^ q * t) t := by
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (1 / (y - x) + 1) (show (1 : ℝ) < 2 by norm_num)
  have hyx : 0 < y - x := by linarith
  have h1 : 1 / (y - x) < 2 ^ (q + 1) - 1 := by
    have : (2 : ℝ) ^ q ≤ 2 ^ (q + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  set D : ℝ := 2 ^ (q + 1) - 1 with hD
  have hD0 : 0 < D := lt_trans (by positivity) h1
  have h2 : 1 < D * (y - x) := by rwa [div_lt_iff₀ hyx] at h1
  refine ⟨(⌊D * x⌋ + 1) / D, ⟨?_, ?_⟩, q + 1, by omega, ⌊D * x⌋ + 1, ?_⟩
  · rw [lt_div_iff₀ hD0]; linarith [Int.lt_floor_add_one (D * x)]
  · rw [div_lt_iff₀ hD0]; nlinarith [Int.floor_le (D * x)]
  · have : (2 : ℝ) ^ (q + 1) = D + 1 := by rw [hD]; ring
    rw [this]; push_cast; field_simp; ring

/-- The angles of a finite set of classes in an interval of length at most `1` are finitely many. -/
lemma finite_class_inter (hθ : FinOrb θ) {x y : ℝ} (h : y ≤ x + 1) : {t | t ∈ Ioo x y ∧ ∃ n : ℕ, Cong t (2 ^ n * θ)}.Finite := by
  refine Set.Finite.of_finite_image (f := Int.fract) (hθ.finite.subset ?_) ?_
  · rintro _ ⟨t, ⟨-, n, hn⟩, rfl⟩; exact ⟨n, hn.fract.symm⟩
  · rintro s ⟨hs, -⟩ t ⟨ht, -⟩ e
    exact (cong_of_fract e).eq_of_mem (a := x) ⟨hs.1, by linarith [hs.2]⟩ ⟨ht.1, by linarith [ht.2]⟩

/-- The angles of the period `q` in a bounded interval are finitely many. -/
lemma finite_periodic {q : ℕ} (hq : 1 ≤ q) (x y : ℝ) : {t | t ∈ Icc x y ∧ Cong (2 ^ q * t) t}.Finite := by
  have h1 : (1 : ℝ) < 2 ^ q := one_lt_pow₀ (by norm_num) (by omega)
  have h0 : (0 : ℝ) < 2 ^ q - 1 := by linarith
  refine ((Set.finite_Icc ⌊(2 ^ q - 1) * x⌋ ⌈(2 ^ q - 1) * y⌉).image fun m : ℤ => (m : ℝ) / (2 ^ q - 1)).subset ?_
  rintro t ⟨⟨h2, h3⟩, m, hm⟩
  have e : (2 ^ q - 1) * t = m := by linarith
  refine ⟨m, ⟨?_, ?_⟩, by show (m : ℝ) / _ = t; rw [← e]; field_simp⟩
  · have : (⌊((2 : ℝ) ^ q - 1) * x⌋ : ℝ) ≤ m := (Int.floor_le _).trans (by rw [← e]; exact mul_le_mul_of_nonneg_left h2 h0.le)
    exact_mod_cast this
  · have : (m : ℝ) ≤ ⌈((2 : ℝ) ^ q - 1) * y⌉ := le_trans (by rw [← e]; exact mul_le_mul_of_nonneg_left h3 h0.le) (Int.le_ceil _)
    exact_mod_cast this

lemma exists_word (θ : ℝ) (n : ℕ) (x : ℝ) : ∃ w : List ℤ, w.length = n ∧ Starts θ w x := by
  induction n generalizing x with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ n ih =>
    obtain ⟨w, h1, h2⟩ := ih (2 * x)
    exact ⟨bit θ x :: w, by simp [h1], (bit_mod _ _).symm, h2⟩

/-- The conditions on the pair of the sector `(lo, hi)`. -/
structure PairAt (θ : ℝ) (Q n : ℕ) (ηs : ℕ → ℝ) (lo hi : ℝ) (d : PairData) : Prop where
  lo_eq : d.lo = lo
  hi_eq : d.hi = hi
  lt : d.lo < d.A ∧ d.A < d.B ∧ d.B < d.hi
  fin : FinOrb d.A ∧ FinOrb d.B
  sameAB : Same θ d.A d.B
  not_same : ¬ Same θ d.A lo
  not_theta : ∀ n : ℕ, ¬ Cong (2 ^ n * d.A) θ ∧ ¬ Cong (2 ^ n * d.B) θ
  gap : ∀ (n : ℕ) (m : ℤ), 2 ^ n * θ + m ∉ Ioc d.lo d.A ∧ 2 ^ n * θ + m ∉ Ico d.B d.hi
  falls : d.i < n ∧ Cong (2 ^ d.m * d.A) (ηs d.i) ∧ Cong (2 ^ Q * (2 ^ d.m * d.B)) (2 ^ d.m * d.B) ∧ ∀ j : ℕ, ¬ Same θ (ηs d.i) (2 ^ j * θ)

namespace Family

variable {Q n : ℕ} {ηs : ℕ → ℝ} (F : Family θ Q n ηs) (H : RayAtValue c θ k p)
include F H

/-- **One pair in a sector.** -/
theorem exists_pair {lo hi : ℝ} (hlt : lo < hi) (hle : hi ≤ lo + 1) (hlo : Cong (2 ^ Q * lo) lo) (hhi : Cong (2 ^ Q * hi) hi)
    (hs : Same θ lo hi) (hcons : ∀ t ∈ Ioo lo hi, Cong (2 ^ Q * t) t → ¬ Same θ t lo) : ∃ d, PairAt θ Q n ηs lo hi d := by
  classical
  have hP := H.prep
  obtain ⟨d₀, hd₀, r, hr, hrd⟩ := exists_periodic_between hlt
  have hfin := finite_class_inter H.finOrb hle
  set D : Finset ℝ := insert d₀ hfin.toFinset with hD
  have hDne : D.Nonempty := ⟨d₀, by simp [hD]⟩
  have hDmem : ∀ t ∈ D, t ∈ Ioo lo hi ∧ Off θ t ∧ FinOrb t := by
    intro t ht
    rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨hd₀, off_of_periodic hP.off hr hrd, FinOrb.of_periodic hr hrd⟩
    · obtain ⟨h1, j, hj⟩ := hfin.mem_toFinset.1 ht
      refine ⟨h1, (hP.off_pow j).cong hj.symm, FinOrb.of_falls (n := 0) (by simpa using hj) ?_⟩
      obtain ⟨k, p, hp, h⟩ := H.finOrb
      refine ⟨k, p, hp, ?_⟩
      have := h.mul_pow j
      rwa [← mul_assoc, ← mul_assoc, mul_comm _ ((2 : ℝ) ^ (k + p)), mul_comm _ ((2 : ℝ) ^ k), mul_assoc, mul_assoc] at this
  have hDθ : ∀ (j : ℕ) (m : ℤ), 2 ^ j * θ + m ∈ Ioo lo hi → 2 ^ j * θ + m ∈ D := fun j m hm =>
    Finset.mem_insert_of_mem (hfin.mem_toFinset.2 ⟨hm, j, cong_add_int _ _⟩)
  have hns : ∀ t ∈ D, ¬ Same θ lo t := fun t ht h => by
    obtain ⟨h1, -, h3⟩ := hDmem t ht
    exact hcons t h1 (period_of_same hlo h3 h.symm) h.symm
  set a := D.min' hDne with ha
  set b := D.max' hDne with hb
  have haD := D.min'_mem hDne
  have hbD := D.max'_mem hDne
  obtain ⟨a1, a2, a3⟩ := hDmem _ haD
  obtain ⟨b1, b2, b3⟩ := hDmem _ hbD
  obtain ⟨w, X, Y, hN, m, w1, w2⟩ := exists_sector_word hP F.hQ hlo ⟨a1.1, a1.2.trans_le hle⟩ ⟨b1.1, b1.2.trans_le hle⟩ (D.min'_le _ hbD) a2 b2 a3 b3
    (hns _ haD) (hns _ hbD) fun t ht => hcons t ⟨a1.1.trans ht.1, ht.2.trans b1.2⟩
  obtain ⟨i, hi', t, t1, t2, t3, t4⟩ := F.node X Y hN
  obtain ⟨w', m', v1, v2, v3⟩ := t4 {2 ^ w.length * lo}
  have hA := w1 _ v1
  have hB := w2 _ v2
  have hper := F.per i hi'
  set A : ℝ := G θ w (G θ w' (ηs i) + m') + m with hAdef
  set B : ℝ := G θ w (G θ w' t + m') + m with hBdef
  have hab : a ≤ b := D.min'_le _ hbD
  -- the angles fall on `η_i` and `t`
  have hf : ∀ x : ℝ, Cong (2 ^ w.length * (G θ w (G θ w' x + m') + m)) (G θ w' x) := fun x =>
    (((cong_add_int _ m).mul_pow _).trans (pow_G _ _)).trans (cong_add_int _ _)
  have hf' : ∀ x : ℝ, Cong (2 ^ (w'.length + w.length) * (G θ w (G θ w' x + m') + m)) x := fun x => by
    have := ((hf x).mul_pow w'.length).trans (pow_G w' x)
    rwa [← mul_assoc, ← pow_add] at this
  have fA : FinOrb A := FinOrb.of_falls (hf' _) (FinOrb.of_periodic F.hQ hper)
  have fB : FinOrb B := FinOrb.of_falls (hf' _) (FinOrb.of_periodic F.hQ t1)
  have sAB : Same θ A B := by
    refine ((cong_add_int _ m).same.trans (same_G ?_ w)).trans (cong_add_int _ m).symm.same
    exact ((cong_add_int _ m').same.trans (same_G t2 w')).trans (cong_add_int _ m').symm.same
  have nlo : ¬ Same θ A lo := fun h => v3 _ (Finset.mem_singleton_self _) ((hf _).symm.same.trans (h.mul_pow _))
  have nθ : ∀ {x : ℝ}, Cong (2 ^ Q * x) x → (∀ j : ℕ, ¬ Same θ x (2 ^ j * θ)) → ∀ j : ℕ, ¬ Cong (2 ^ j * (G θ w (G θ w' x + m') + m)) θ := by
    intro x hx hn j h
    have h1 := h.mul_pow (w'.length + w.length)
    have h2 := (hf' x).mul_pow j
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (w'.length + w.length)), mul_assoc] at h1
    have h3 := h2.symm.trans h1
    -- `x` is in the orbit of `θ`
    have h4 := h3.mul_pow (Q * j - j)
    have e : Q * j - j + j = Q * j := Nat.sub_add_cancel (Nat.le_mul_of_pos_left j F.hQ)
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, e] at h4
    exact hn _ ((hx.per_pow j).symm.trans h4).same
  have nA := nθ hper t3
  have nB := nθ t1 fun j h => t3 j (t2.trans h)
  have oA : Off θ A := fun j l e => nA (j + 1) ⟨l, e⟩
  have oB : Off θ B := fun j l e => nB (j + 1) ⟨l, e⟩
  -- `B` is in the sector
  have hBhi : B < hi := by
    rcases eq_or_lt_of_le hle with e | e
    · rw [e]; exact hB.2
    · have hψ := isInvBottcher_psiU H.mem
      obtain ⟨l1, l2, -⟩ := H.landing_rep F.hQ hlo
      have l3 : Lands c hi (lp c lo) := by rw [← H.landing_eq_periodic F.hQ hlo hhi hs]; exact (H.landing_rep F.hQ hhi).1
      have lA := lands_of_finOrb H.mem fA
      have lB : Lands c B (lp c A) := by rw [← H.landing_eq fA fB oA oB sAB]; exact lands_of_finOrb H.mem fB
      have hne : lp c A ≠ lp c lo := fun h => nlo (H.same_of_lands oA (off_of_periodic hP.off F.hQ hlo) (by rw [← h]; exact lA) l1
        (H.periodic_ne F.hQ l2))
      have hside : PtSide (psiU c) lo hi (lp c lo) (lp c A) := hψ.ptSide_of_landing e (tendsto_extRay_of_dynRay l1) hA.1 (hA.2.trans a1.2)
        (tendsto_extRay_of_dynRay lA) hne
      obtain ⟨l, g1, g2⟩ := PtSide.angle H.mem hlt e l1 l3 hside lB
      have := (cong_add_int B l).eq_of_mem (a := lo) ⟨g1, by linarith⟩ ⟨by linarith [hB.1, b1.1], hB.2⟩
      linarith
  refine ⟨⟨lo, A, B, hi, w'.length + w.length, i⟩, rfl, rfl, ⟨hA.1, by show A < B; linarith [hA.2, hB.1], hBhi⟩, ⟨fA, fB⟩, sAB, nlo,
    fun j => ⟨nA j, nB j⟩, fun j l => ⟨fun h => ?_, fun h => ?_⟩, hi', hf' _, ?_, t3⟩
  · have h1 := D.min'_le _ (hDθ j l ⟨h.1, h.2.trans_lt (hA.2.trans a1.2)⟩)
    have h2 : 2 ^ j * θ + l ≤ A := h.2
    linarith [hA.2]
  · have h1 := D.le_max' _ (hDθ j l ⟨by have : B ≤ 2 ^ j * θ + l := h.1; linarith [hB.1, b1.1], h.2⟩)
    have h2 : B ≤ 2 ^ j * θ + l := h.1
    linarith [hB.1]
  · exact (((hf' t).mul_pow Q).trans t1).trans (hf' t).symm

/-- **The cell of a periodic ray `η`.** -/
theorem exists_sectorCell {η : ℝ} (hη : Cong (2 ^ Q * η) η) : ∃ (W : List ℤ) (S : Finset PairData), W.length = Q ∧ SectorCell θ η W S ∧
    ∀ d ∈ S, d.i < n ∧ Cong (2 ^ d.m * d.A) (ηs d.i) ∧ Cong (2 ^ Q * (2 ^ d.m * d.B)) (2 ^ d.m * d.B) ∧
      ∀ j : ℕ, ¬ Same θ (ηs d.i) (2 ^ j * θ) := by
  classical
  obtain ⟨W, hWl, hWs⟩ := exists_word θ Q η
  have hW0 : W ≠ [] := by rintro rfl; have := F.hQ; simp at hWl; omega
  -- the rays of the class of `η`
  have hRf : {t | t ∈ Icc η (η + 1) ∧ Cong (2 ^ Q * t) t ∧ Same θ t η}.Finite :=
    (finite_periodic F.hQ η (η + 1)).subset fun t ht => ⟨ht.1, ht.2.1⟩
  set R := hRf.toFinset with hR
  have hmem : ∀ t, t ∈ R ↔ t ∈ Icc η (η + 1) ∧ Cong (2 ^ Q * t) t ∧ Same θ t η := fun t => hRf.mem_toFinset
  have hη0 : η ∈ R := (hmem _).2 ⟨⟨le_rfl, by linarith⟩, hη, Same.refl _⟩
  have c1 : Cong (η + 1) η := ⟨1, by push_cast; ring⟩
  have hη1 : η + 1 ∈ R := (hmem _).2 ⟨⟨by linarith, le_rfl⟩, ((c1.mul_pow Q).trans hη).trans c1.symm, c1.same⟩
  -- the next ray
  have hnext : ∀ lo ∈ R, lo < η + 1 → ∃ hi ∈ R, lo < hi ∧ ∀ t ∈ R, lo < t → hi ≤ t := by
    intro lo hlo h
    have hne : (R.filter fun t => lo < t).Nonempty := ⟨η + 1, Finset.mem_filter.2 ⟨hη1, h⟩⟩
    have h1 := Finset.mem_filter.1 ((R.filter fun t => lo < t).min'_mem hne)
    exact ⟨_, h1.1, h1.2, fun t ht h => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ht, h⟩)⟩
  have hpair : ∀ lo, ∃ hi d, lo ∈ R → lo < η + 1 → hi ∈ R ∧ lo < hi ∧ (∀ t ∈ R, lo < t → hi ≤ t) ∧ PairAt θ Q n ηs lo hi d := by
    intro lo
    by_cases h : lo ∈ R ∧ lo < η + 1
    · obtain ⟨hi, h1, h2, h3⟩ := hnext lo h.1 h.2
      obtain ⟨g1, g2, g3⟩ := (hmem _).1 h.1
      obtain ⟨g1', g2', g3'⟩ := (hmem _).1 h1
      obtain ⟨d, hd⟩ := F.exists_pair H h2 (by linarith [g1.1, g1'.2]) g2 g2' (g3.trans g3'.symm) fun t ht ht1 ht2 =>
        absurd (h3 t ((hmem _).2 ⟨⟨by linarith [ht.1, g1.1], by linarith [ht.2, g1'.2]⟩, ht1, ht2.trans g3⟩) ht.1) (not_le.2 ht.2)
      exact ⟨hi, d, fun _ _ => ⟨h1, h2, h3, hd⟩⟩
    · exact ⟨0, ⟨0, 0, 0, 0, 0, 0⟩, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose nx f hnf using hpair
  set S := (R.filter fun t => t < η + 1).image f with hS
  have hSm : ∀ d ∈ S, ∃ lo ∈ R, lo < η + 1 ∧ f lo = d := fun d hd => by
    obtain ⟨lo, h1, h2⟩ := Finset.mem_image.1 hd
    exact ⟨lo, (Finset.mem_filter.1 h1).1, (Finset.mem_filter.1 h1).2, h2⟩
  -- the branch of `W` fixes the rays modulo `1`
  have hfixc : ∀ t ∈ R, Cong (G θ W t) t := by
    intro t ht
    obtain ⟨-, h2, h3⟩ := (hmem _).1 ht
    have e1 := pow_G (θ := θ) W t
    have h4 : Same θ (G θ W t) t := same_of_starts (starts_G _ _) (h3.symm.starts hWs) (e1.same.trans (by rw [hWl]; exact h2.symm.same))
    have h5 := period_of_same h2 (FinOrb.of_falls e1 (FinOrb.of_periodic F.hQ h2)) h4
    rw [hWl] at e1
    exact h5.symm.trans e1
  obtain ⟨m₀, hm₀⟩ := hfixc η hη0
  have hGm := G_strictMono θ W
  have hfix : ∀ t ∈ R, G θ W t = t + m₀ := by
    intro t ht
    obtain ⟨⟨h1, h1'⟩, -, -⟩ := (hmem _).1 ht
    rcases eq_or_lt_of_le h1 with e | h1
    · rw [← e]; exact hm₀
    rcases eq_or_lt_of_le h1' with e | h1'
    · rw [e, G_add_one, hm₀]; ring
    · have g1 := hGm h1
      have g2 := hGm h1'
      rw [G_add_one, hm₀] at g2
      rw [hm₀] at g1
      exact ((hfixc t ht).trans (cong_add_int t m₀).symm).eq_of_mem (a := η + m₀) ⟨g1, by linarith⟩ ⟨by linarith, by linarith⟩
  have hRθ : ∀ t ∈ R, ∀ u u', W = u' ++ u → ∀ m : ℤ, θ + m ≠ G θ u t := by
    intro t ht u u' hW m e
    have h1 := SectorCell.suffix_periodic hW (hfix t ht) (by rw [hWl]; exact ((hmem _).1 ht).2.1)
    rw [hWl] at h1
    exact H.prep.not_same F.hQ h1 (by rw [← e]; exact (cong_add_int _ _).same)
  refine ⟨W, S, hWl, ⟨hW0, ?_, ?_, ?_, by rw [hWl]; exact hη, hWs, ?_, ⟨m₀, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Finset.Nonempty.image ⟨η, Finset.mem_filter.2 ⟨hη0, by linarith⟩⟩ f
  · intro d hd
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    obtain ⟨g1, g2, g3, P⟩ := hnf lo h1 h2
    exact ⟨P.lt.1, P.lt.2.1, P.lt.2.2, by rw [P.lo_eq, P.hi_eq]; linarith [((hmem _).1 h1).1.1, ((hmem _).1 g1).1.2]⟩
  · intro d hd e he m hm1 hm2
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    obtain ⟨lo', h1', h2', rfl⟩ := hSm e he
    obtain ⟨g1, g2, g3, P⟩ := hnf lo h1 h2
    obtain ⟨g1', g2', g3', P'⟩ := hnf lo' h1' h2'
    rw [P.lo_eq, P'.hi_eq] at hm1
    rw [P'.lo_eq, P.hi_eq] at hm2
    have r1 := ((hmem _).1 h1).1
    have r2 := ((hmem _).1 h1').1
    have r3 := ((hmem _).1 g1).1
    have r4 := ((hmem _).1 g1').1
    have q1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [r1.1, r4.2]
    have q2 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [r2.1, r3.2]
    have q1 := Int.cast_lt.1 q1
    have q2 := Int.cast_lt.1 q2
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero, add_zero] at hm1 hm2
    rcases lt_trichotomy lo lo' with h | h | h
    · exact absurd (g3 _ h1' h) (not_le.2 hm2)
    · exact ⟨by rw [h], rfl⟩
    · exact absurd (g3' _ h1 h) (not_le.2 hm1)
  · intro d hd
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    obtain ⟨g1, -, -, P⟩ := hnf lo h1 h2
    rw [P.lo_eq, P.hi_eq]; exact ⟨((hmem _).1 h1).2.2, ((hmem _).1 g1).2.2⟩
  · intro d hd
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    obtain ⟨g1, -, -, P⟩ := hnf lo h1 h2
    rw [P.lo_eq, P.hi_eq]; exact ⟨hfix _ h1, hfix _ g1⟩
  · intro d hd
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    exact (hnf lo h1 h2).2.2.2.fin
  · intro d hd
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    exact (hnf lo h1 h2).2.2.2.sameAB
  · intro d hd h
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    exact (hnf lo h1 h2).2.2.2.not_same (h.trans ((hmem _).1 h1).2.2.symm)
  · intro d hd
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    exact (hnf lo h1 h2).2.2.2.not_theta
  · intro d hd
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    exact (hnf lo h1 h2).2.2.2.gap
  · -- the sectors cover the circle off the rays
    intro u u' hW
    set m : ℤ := -⌊θ - G θ u η⌋ with hm
    have s1 : G θ u η < θ + m := lt_of_le_of_ne (by rw [hm]; push_cast; linarith [Int.floor_le (θ - G θ u η)]) (hRθ η hη0 u u' hW m).symm
    have s2 : θ + m < G θ u (η + 1) := by rw [G_add_one, hm]; push_cast; linarith [Int.lt_floor_add_one (θ - G θ u η)]
    have hne : (R.filter fun t => G θ u t < θ + m).Nonempty := ⟨η, Finset.mem_filter.2 ⟨hη0, s1⟩⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ((R.filter fun t => G θ u t < θ + m).max'_mem hne)
    set lo := (R.filter fun t => G θ u t < θ + m).max' hne with hlo
    have h3 : lo < η + 1 := (G_strictMono θ u).lt_iff_lt.1 (h2.trans s2)
    obtain ⟨g1, g2, g3, P⟩ := hnf lo h1 h3
    refine ⟨f lo, Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨h1, h3⟩), m, by rw [P.lo_eq]; exact h2, ?_⟩
    rw [P.hi_eq]
    refine lt_of_le_of_ne ?_ (hRθ _ g1 u u' hW m)
    by_contra hcon
    push Not at hcon
    exact absurd (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨g1, hcon⟩)) (not_le.2 g2)
  · intro d hd
    obtain ⟨lo, h1, h2, rfl⟩ := hSm d hd
    exact (hnf lo h1 h2).2.2.2.falls

end Family

/-! ## The theorem -/

/-- **Every Misiurewicz parameter with a rational ray is good.** -/
theorem RayAtValue.goodParam (H : RayAtValue c θ k p) : GoodParam c := by
  obtain ⟨Q, n, ηs, F, hn⟩ := H.exists_family
  have M : Marked c Q (n + 1) ηs := ⟨F.hQ, H.mem, F.per, fun i hi => (H.landing_rep F.hQ (F.per i hi)).2.2⟩
  refine ⟨Q, n + 1, ηs, M, fun i hi => ?_, k, n, by omega, ?_⟩
  · obtain ⟨W, S, rfl, C, hC⟩ := F.exists_sectorCell H (F.per i hi)
    exact C.trivialFibre H M hi rfl hC
  · rw [hn]; exact (H.lands.iterate H.mem k).lp_eq.symm

/-- **Lemma T holds where a rational ray lands at the critical value and `0` is not periodic.** -/
theorem RayAtValue.nonempty_parameterRealization (H : RayAtValue c θ k p) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c b) := H.goodParam.nonempty_parameterRealization b

/-- **Lemma T at every Misiurewicz parameter with a rational ray.** Let `f_c^{m+q}(c) = f_c^m(c)`, let `0` be not periodic, and let the dynamical ray of a
rational angle land at `c`. -/
theorem nonempty_parameterRealization_misiurewicz {m q : ℕ} (hq : 1 ≤ q) (hc : (fc c)^[m + q] c = (fc c)^[m] c)
    (h0 : ∀ n : ℕ, 1 ≤ n → (fc c)^[n] 0 ≠ 0) {θ : ℚ} (hθ : Lands c θ c) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c b) := by
  have hM : c ∈ MandelbrotSet := mem_mandelbrot_of_falls (k := m) hq (by rw [← Function.iterate_add_apply, add_comm q m]; exact hc)
  obtain ⟨k, p, hp, l, hl⟩ := exists_preperiodic_rat θ
  have H : RayAtValue c θ k p := ⟨hM, hp, ⟨l, by rw [← hl]; ring⟩, hθ, h0⟩
  exact H.nonempty_parameterRealization b

/-- **Lemma T at the landing point of a rational parameter ray**, if `f_c^p` has no parabolic fixed point there; `p` is the period of `2^k θ`. There is no
hypothesis on dynamical rays. The parameters excluded are finitely many for each `p` (`finite_parabolic`). -/
theorem nonempty_parameterRealization_of_paraRay {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p) (hper : ∃ m : ℤ, (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m)
    (hpara : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c)) (hpar : ∀ z, (fc c)^[p] z = z → deriv ((fc c)^[p]) z ≠ 1) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c b) := by
  have hM := mem_mandelbrot_of_tendsto hpara
  obtain ⟨m, hm⟩ := hper
  obtain ⟨z, hz, hfix, hrep⟩ := landing_repelling_of_not_parabolic hM hp hm fun ⟨z, h1, h2⟩ => hpar z h1 h2
  have hl : Lands c θ c := dynRay_lands_at_paraRay_landing hp (k := k) (m := m) (by rw [← hm]; ring) hpara hz hrep
  have hkz : (fc c)^[k] c = z := tendsto_nhds_unique (hl.iterate hM k) hz
  have H : RayAtValue c θ k p := ⟨hM, hp, ⟨m, hm⟩, hl, fun n hn h => by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, fc_zero_eq] at h
    exact iterate_ne_zero_of_repelling hp hfix hkz hrep j h⟩
  exact H.nonempty_parameterRealization b

end

end MLC.Quadratic

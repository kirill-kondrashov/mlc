import Mlc.Research.RayNest

/-!
# Lemma T from a nest of wakes with inner pairs

Let `RayNest` be a nest around `θ₀`, `ϑ = 2^k θ₀`. Suppose (`NestInner`) that the pair `(ϑ - a, ϑ + b)` is approximated from inside by
pairs `(ϑ - a_l, ϑ + b_l)`: for `c ∈ M ∩ Ω` off a finite set they land together, and every point of `K_c` inside the first pair is inside
one of them.

* `RayNest.inner_rays`: the parameter rays `θ₀ - a_l/2^n`, `θ₀ + b_l/2^n` land together at a point of the wake `W_j`.
* `RayNest.isPreconnected_inter`: **`M ∩ W_j` is connected**: the closed limbs of these smaller wakes cover it up to a countable set.
* **`RayNest.nonempty_parameterRealization`**: Lemma T holds at the landing point `c₀` of the parameter ray `θ₀`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {θ₀ a b φ₁ φ₂ : ℝ} {x₀ : ℂ} {k p r q : ℕ}

/-- The pairs that approximate the pair `(ϑ - a, ϑ + b)` from inside, `ϑ = 2^k θ₀`. -/
structure NestInner (θ₀ a b φ₁ φ₂ : ℝ) (x₀ : ℂ) (k q : ℕ) (a' b' : ℕ → ℝ) (r' : ℕ → ℕ) (Z : Set ℂ) : Prop where
  fin : Z.Finite
  a_pos : ∀ l, 0 < a' l
  a_lt : ∀ l, a' l < a
  b_pos : ∀ l, 0 < b' l
  b_lt : ∀ l, b' l < b
  perA : ∀ l, ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ r' l * (2 ^ k * θ₀ - a' l)) = 2 ^ r' l * (2 ^ k * θ₀ - a' l) + m
  perB : ∀ l, ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ r' l * (2 ^ k * θ₀ + b' l)) = 2 ^ r' l * (2 ^ k * θ₀ + b' l) + m
  tail : ∀ c ∈ MandelbrotSet, c ∈ wake φ₁ φ₂ x₀ → ∀ l, ∃ α : ℂ, Lands c (2 ^ r' l * (2 ^ k * θ₀ - a' l)) α ∧
    Lands c (2 ^ r' l * (2 ^ k * θ₀ + b' l)) α ∧ 1 < ‖deriv ((fc c)^[q]) α‖
  ne : ∀ c ∈ MandelbrotSet, c ∈ wake φ₁ φ₂ x₀ → ∀ l v, Lands c (2 ^ k * θ₀ - a) v →
    ¬ Lands c (2 ^ k * θ₀ - a' l) v ∧ ¬ Lands c (2 ^ k * θ₀ + b' l) v
  land : ∀ c ∈ MandelbrotSet, c ∈ wake φ₁ φ₂ x₀ → c ∉ Z → ∀ l, ∃ v, Lands c (2 ^ k * θ₀ - a' l) v ∧ Lands c (2 ^ k * θ₀ + b' l) v
  rigid : ∀ c ∈ MandelbrotSet, c ∈ wake φ₁ φ₂ x₀ → c ∉ Z → ∀ v, Lands c (2 ^ k * θ₀ - a) v → Lands c (2 ^ k * θ₀ + b) v →
    ∀ x ∈ K c, PtSide (psiU c) (2 ^ k * θ₀ - a) (2 ^ k * θ₀ + b) v x →
      ∃ l w, Lands c (2 ^ k * θ₀ - a' l) w ∧ PtSide (psiU c) (2 ^ k * θ₀ - a' l) (2 ^ k * θ₀ + b' l) w x

/-- A pair of a chain inside another chain lands together if `c` is outside the pairs of the outer chain. -/
theorem inner_chain {u u' s s' : ℝ} {N r' q : ℕ} (hc : c ∈ MandelbrotSet) (A : ChainAngles s s' N r' q)
    (hO : ∀ i, 1 ≤ i → i ≤ N → ChainOpp c u u' i) (hus : u < s) (hsu : s' < u') (T : ChainTop c s s' N r' q) :
    ∀ i ≤ N, ChainLand c s s' i := by
  have H : ∀ d, d ≤ N → ChainLand c s s' (N - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      obtain ⟨v, -, h₁, h₂, -⟩ := T
      exact ⟨v, h₁, h₂⟩
    | succ d ih =>
      intro hd
      obtain ⟨w, hw₁, hw₂⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, N - d = i + 1 := ⟨N - d - 1, by omega⟩
      rw [show N - (d + 1) = i by omega]
      rw [hi] at hw₁ hw₂
      have h2 : (0 : ℝ) < 2 ^ (i + 1) := by positivity
      have hl := A.lt_i (i + 1)
      exact A.step hc (by omega) (SideIn.mono hc (hO (i + 1) (by omega) (by omega)) (by nlinarith) (by nlinarith) (by linarith)
        hw₂ (tendsto_dynRay_add_int 1 (by push_cast; ring) hw₁))
  intro i hi
  have := H (N - i) (by omega)
  rwa [show N - (N - i) = i by omega] at this

namespace RayNest

variable {J : ℕ} {y : ℕ → ℂ} {a' b' : ℕ → ℝ} {r' : ℕ → ℕ} {Z : Set ℂ}

lemma inner_angles (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) (I : NestInner θ₀ a b φ₁ φ₂ x₀ k q a' b' r' Z) (j l : ℕ) :
    ChainAngles (nestAngle θ₀ k p (-a' l) j) (nestAngle θ₀ k p (b' l) j) (k + p * j) (r' l) q :=
  chainAngles_nest H.hq (I.a_pos l) (I.b_pos l) (by linarith [I.a_lt l, I.b_lt l, H.hab]) H.per (I.perA l) (I.perB l) j

lemma inner_lt (I : NestInner θ₀ a b φ₁ φ₂ x₀ k q a' b' r' Z) (j l : ℕ) :
    nestAngle θ₀ k p (-a) j < nestAngle θ₀ k p (-a' l) j ∧ nestAngle θ₀ k p (-a' l) j < θ₀ ∧
      θ₀ < nestAngle θ₀ k p (b' l) j ∧ nestAngle θ₀ k p (b' l) j < nestAngle θ₀ k p b j := by
  have h : (0 : ℝ) < 2 ^ (k + p * j) := by positivity
  have h1 := div_lt_div_of_pos_right (neg_lt_neg (I.a_lt l)) h
  have h2 := div_neg_of_neg_of_pos (neg_neg_of_pos (I.a_pos l)) h
  have h3 := div_pos (I.b_pos l) h
  have h4 := div_lt_div_of_pos_right (I.b_lt l) h
  unfold nestAngle
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The inner chains at a parameter of the wake `W_j`, off a finite set. -/
theorem inner_data (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) (I : NestInner θ₀ a b φ₁ φ₂ x₀ k q a' b' r' Z) {j : ℕ} (hj : J ≤ j)
    (l : ℕ) (hc : c ∈ MandelbrotSet) (hcW : c ∈ W θ₀ a b k p y j) (hcT : c ∉ tailP (k + p * j + r) q) (hcZ : c ∉ Z) :
    (∀ i ≤ k + p * j, ChainLand c (nestAngle θ₀ k p (-a' l) j) (nestAngle θ₀ k p (b' l) j) i) ∧
      (c ∉ tailP (k + p * j + r' l) q → SideData (nestAngle θ₀ k p (-a' l) j) (nestAngle θ₀ k p (b' l) j) c) := by
  have hcΩ := H.W_subset hj hcW
  obtain ⟨-, hO, -⟩ := H.chain hj hc hcW hcT
  obtain ⟨g1, -, -, g4⟩ := inner_lt (p := p) I j l
  have A := H.inner_angles I j l
  obtain ⟨v, hv₁, hv₂⟩ := I.land c hc hcΩ hcZ l
  obtain ⟨α, hα₁, hα₂, hrep⟩ := I.tail c hc hcΩ l
  have T := chainTop_nest H.per hv₁ hv₂ hα₁ hα₂ hrep j
  have hL := inner_chain hc A hO g1 g4 T
  exact ⟨hL, fun hT => by simpa using A.sideData hc T hT (Nat.zero_le _) (hL 0 (Nat.zero_le _))⟩

/-- **The inner parameter rays land together** at a point of `W_j`, if `y_j` is not the root `x₀`. -/
theorem inner_rays (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) (I : NestInner θ₀ a b φ₁ φ₂ x₀ k q a' b' r' Z) {j : ℕ} (hj : J ≤ j)
    (hyx : y j ≠ x₀) (l : ℕ) : ∃ s : ℂ, Tendsto (paraRay (nestAngle θ₀ k p (-a' l) j)) (𝓝[>] 1) (𝓝 s) ∧
      Tendsto (paraRay (nestAngle θ₀ k p (b' l) j)) (𝓝[>] 1) (𝓝 s) ∧ s ∈ W θ₀ a b k p y j ∧
      wake (nestAngle θ₀ k p (-a' l) j) (nestAngle θ₀ k p (b' l) j) s ⊆ W θ₀ a b k p y j := by
  have l₁ := H.ray₁ j hj
  have l₂ := H.ray₂ j hj
  obtain ⟨g1, g2, g3, g4⟩ := inner_lt (p := p) I j l
  obtain ⟨-, -, s3⟩ := H.mem_sector j
  have A := H.inner_angles I j l
  have hyM := mem_mandelbrot_of_tendsto l₁
  have hyΩ : y j ∈ wake φ₁ φ₂ x₀ := mem_wake_of_tendsto H.land₁ H.land₂ (by linarith [H.lt₁, H.lt₂]) H.lt₃
    ⟨H.in₁ j hj, by linarith [H.in₂ j hj]⟩ l₁ hyx
  -- the inner rays do not land at `y_j`
  have hv : ∃ v, Lands (y j) (2 ^ k * θ₀ - a) v ∧ (fc (y j))^[k + p * j] (y j) = v := by
    obtain ⟨-, v, α, -, -, a1, a2, a3, a4, a5, -⟩ := H.good _ hyM hyΩ
    obtain ⟨-, α', -, -, t, -, trep⟩ := chainTop_nest H.per a1 a2 a3 a4 a5 j
    obtain ⟨m₁, hm₁⟩ := (H.angles j).per₁
    have d := dynRay_lands_at_paraRay_landing H.hq (by rw [pow_add, mul_right_comm, mul_comm, hm₁]) l₁ t trep
    have h1 := Lands.iterate hyM d (k + p * j)
    obtain ⟨m, hm⟩ := nestAngle_shift H.per j
    have hm := hm (-a) 0
    simp only [add_zero, mul_zero, pow_zero, div_one] at hm
    rw [hm] at h1
    exact ⟨v, a1, tendsto_nhds_unique h1 (tendsto_dynRay_add_int m (by ring) a1)⟩
  obtain ⟨v, hv₁, hv₂⟩ := hv
  have hne : ∀ {t : ℝ} {s : ℂ}, (∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ (k + p * j + r' l) * nestAngle θ₀ k p t j) =
      2 ^ (k + p * j + r' l) * nestAngle θ₀ k p t j + m) →
      (∃ α, Lands (y j) (2 ^ r' l * (2 ^ k * θ₀ + t)) α ∧ 1 < ‖deriv ((fc (y j))^[q]) α‖) →
      ¬ Lands (y j) (2 ^ k * θ₀ + t) v → Tendsto (paraRay (nestAngle θ₀ k p t j)) (𝓝[>] 1) (𝓝 s) → s ≠ y j := by
    rintro t s ⟨m₁, hm₁⟩ ⟨α, hα, hrep⟩ hnv hs rfl
    obtain ⟨m, hm⟩ := nestAngle_shift H.per j
    have hm := hm t 0
    simp only [add_zero, mul_zero, pow_zero, div_one] at hm
    have t1 : Lands (y j) (2 ^ (k + p * j + r' l) * nestAngle θ₀ k p t j) α := by
      refine tendsto_dynRay_add_int (2 ^ r' l * m) ?_ hα
      rw [pow_add (2 : ℝ) (k + p * j), mul_comm ((2 : ℝ) ^ (k + p * j)), mul_assoc, hm]
      push_cast; ring
    have d := dynRay_lands_at_paraRay_landing H.hq (by rw [pow_add, mul_right_comm, mul_comm, hm₁]) hs t1 hrep
    have h1 := Lands.iterate hyM d (k + p * j)
    rw [hv₂, hm] at h1
    exact hnv (tendsto_dynRay_add_int (-m) (by push_cast; ring) h1)
  obtain ⟨α, hα₁, hα₂, hrep⟩ := I.tail _ hyM hyΩ l
  obtain ⟨n1, n2⟩ := I.ne _ hyM hyΩ l v hv₁
  obtain ⟨s₁, hs₁⟩ := exists_paraRay_landing_of_per A.hq A.per₁
  obtain ⟨s₂, hs₂⟩ := exists_paraRay_landing_of_per A.hq A.per₂
  have hs₁W := mem_wake_of_tendsto l₁ l₂ (by linarith) s3 ⟨g1, by linarith⟩ hs₁
    (hne A.per₁ ⟨α, by simpa [sub_eq_add_neg] using hα₁, hrep⟩ (by simpa [sub_eq_add_neg] using n1) hs₁)
  have hs₂W := mem_wake_of_tendsto l₁ l₂ (by linarith) s3 ⟨by linarith, g4⟩ hs₂ (hne A.per₂ ⟨α, hα₂, hrep⟩ n2 hs₂)
  have hsec : ∀ φ t : ℝ, nestAngle θ₀ k p (-a) j < φ → φ < nestAngle θ₀ k p b j → 1 < t → paraRay φ t ∈ W θ₀ a b k p y j :=
    fun φ t h1 h2 ht => paraSector_subset_wake (by linarith) s3 hyM ⟨(φ, t), ⟨⟨h1, h2⟩, ht⟩, rfl⟩
  have hfin : (tailP (k + p * j + r) q ∪ tailP (k + p * j + r' l) q ∪ Z).Finite :=
    ((finite_tailP _ H.hq).union (finite_tailP _ H.hq)).union I.fin
  obtain ⟨tA, htA, hA⟩ := exists_paraRay_not_mem_finite θ₀ hfin
  obtain ⟨tB, htB, hB⟩ := exists_paraRay_not_mem_finite ((nestAngle θ₀ k p (b' l) j + nestAngle θ₀ k p b j) / 2) hfin
  have e : s₁ = s₂ := paraRays_land_together (isOpen_wake l₁ l₂) isPreconnected_wake (by linarith) (by linarith) hs₁ hs₂
    (fun t ht => hsec _ t g1 (by linarith) ht) (fun t ht => hsec _ t (by linarith) g4 ht) hs₁W hs₂W hfin
    ⟨_, tA, htA, g2, g3, hsec _ _ (by linarith) (by linarith) htA, hA⟩
    ⟨_, tB, htB, by linarith, by linarith, hsec _ _ (by linarith) (by linarith) htB, hB⟩
    fun c hc hcM => by
      have hcE : c ∉ tailP (k + p * j + r) q ∪ tailP (k + p * j + r' l) q ∪ Z := fun h => hc.2 (Or.inr h)
      rw [mem_union, mem_union, not_or, not_or] at hcE
      exact (H.inner_data I hj l hcM hc.1 hcE.1.1 hcE.2).2 hcE.1.2
  subst e
  exact ⟨s₁, hs₁, hs₂, hs₁W, wake_subset_wake l₁ l₂ hs₁ hs₂ (by linarith) g1 g4 s3⟩

/-- **`M ∩ W_j` is connected** if `y_j` is not the root `x₀`. -/
theorem isPreconnected_inter (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) (I : NestInner θ₀ a b φ₁ φ₂ x₀ k q a' b' r' Z) {j : ℕ}
    (hj : J ≤ j) (hyx : y j ≠ x₀) : IsPreconnected (MandelbrotSet ∩ W θ₀ a b k p y j) := by
  have l₁ := H.ray₁ j hj
  have l₂ := H.ray₂ j hj
  choose s hs₁ hs₂ hsW hV using fun l => H.inner_rays I hj hyx l
  obtain ⟨-, -, s3⟩ := H.mem_sector j
  have hb := fun l => inner_lt (p := p) I j l
  set V : ℕ → Set ℂ := fun l => wake (nestAngle θ₀ k p (-a' l) j) (nestAngle θ₀ k p (b' l) j) (s l) with hVdef
  -- the landing point of `θ₀` is in every closed limb
  obtain ⟨c₀, hc₀⟩ := exists_paraRay_landing_of_per H.hp H.per
  have hM := mem_mandelbrot_of_tendsto hc₀
  have h0V : ∀ l, c₀ ∈ MandelbrotSet ∩ closure (V l) := fun l => by
    obtain ⟨g1, g2, g3, g4⟩ := hb l
    exact ⟨hM, mem_closure_wake_of_tendsto (hs₁ l) (hs₂ l) (by linarith) ⟨g2, g3⟩ hc₀⟩
  have hVW : ∀ l, MandelbrotSet ∩ closure (V l) ⊆ W θ₀ a b k p y j := by
    rintro l c ⟨hcM, hcl⟩
    by_cases hcV : c ∈ V l
    · exact hV l hcV
    have hfr : c ∈ frontier (V l) := ⟨hcl, by rwa [(isOpen_wake (hs₁ l) (hs₂ l)).interior_eq]⟩
    rcases frontier_wake_subset (hs₁ l) (hs₂ l) hfr with e | ⟨t, ht, e | e⟩
    · rw [e]; exact hsW l
    · exact (paraRay_mem ht (e ▸ hcM)).elim
    · exact (paraRay_mem ht (e ▸ hcM)).elim
  refine isPreconnected_inter_of_countable (A := ⋃ l, MandelbrotSet ∩ closure (V l)) (p := c₀)
    (isOpen_wake l₁ l₂) (isPreconnected_mandelbrot_inter_closure_wake l₁ l₂)
    (isPreconnected_iUnion ⟨c₀, mem_iInter.2 h0V⟩ fun l => isPreconnected_mandelbrot_inter_closure_wake (hs₁ l) (hs₂ l))
    (iUnion_subset fun l c hc => ⟨hc.1, hVW l hc⟩) (mem_iUnion.2 ⟨0, h0V 0⟩) ?_
  -- off a countable set, every parameter of `M ∩ W_j` is in some `V_l`
  refine (((countable_iUnion fun n => (finite_tailP n H.hq).countable).union (countable_range s)).union I.fin.countable).mono ?_
  rintro c ⟨⟨hcM, hcW⟩, hcA⟩
  by_contra hcE
  rw [mem_union, mem_union, not_or, not_or, mem_iUnion, not_exists] at hcE
  obtain ⟨⟨hcT, hcs⟩, hcZ⟩ := hcE
  have hψ := isInvBottcher_psiU hcM
  have hcΩ := H.W_subset hj hcW
  obtain ⟨hL, -, hSI, -⟩ := H.chain hj hcM hcW (hcT _)
  choose! w hw using hL
  obtain ⟨m, hm⟩ := nestAngle_shift H.per j
  have hm := fun t => hm t 0
  simp only [add_zero, mul_zero, pow_zero, div_one] at hm
  -- `f^n(c)` is inside the pair around `ϑ`
  have A := H.angles j
  obtain ⟨b1, b2, -⟩ := A.bij hcM hw (i := 0) (k + p * j) (by omega)
  have h0 : c ∈ chainSide c (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) 0 (w 0) := by
    obtain ⟨w₀, g1, -, g3⟩ := sideIn_iff_ptSide.1 hSI
    have g := tendsto_extRay_of_dynRay (hw 0 (Nat.zero_le _)).1
    unfold chainSide
    rw [pow_zero, one_mul] at g ⊢
    rw [one_mul, tendsto_nhds_unique g g1]
    exact g3
  have h1 := b1 ▸ mem_image_of_mem ((fc c)^[k + p * j]) h0
  have hwN := hw (k + p * j) le_rfl
  rw [zero_add] at h1
  unfold chainSide at h1
  rw [hm, hm, setOf_ptSide_add_int, ← sub_eq_add_neg] at h1
  rw [hm, hm] at hwN
  have hcK : c ∈ K c := by
    have := fc_mem_K_iff.2 (zero_mem_K hcM)
    simpa [fc] using this
  have hKit : ∀ n : ℕ, (fc c)^[n] c ∈ K c := fun n => by
    induction n with
    | zero => exact hcK
    | succ n ih => rw [Function.iterate_succ_apply']; exact fc_mem_K_iff.2 ih
  obtain ⟨l, v, hv₁, hvx⟩ := I.rigid c hcM hcΩ hcZ _ (tendsto_dynRay_add_int (-m) (by push_cast; ring) hwN.1)
    (tendsto_dynRay_add_int (-m) (by push_cast; ring) hwN.2) _ (hKit _) h1
  -- pull back
  obtain ⟨g1, g2, g3, g4⟩ := hb l
  have hA' := H.inner_angles I j l
  obtain ⟨hL', hSD⟩ := H.inner_data I hj l hcM hcW (hcT _) hcZ
  choose! w' hw' using hL'
  obtain ⟨b1', -, -⟩ := hA'.bij hcM hw' (i := 0) (k + p * j) (by omega)
  have hwN' := hw' (k + p * j) le_rfl
  have h2 : (fc c)^[k + p * j] c ∈ chainSide c (nestAngle θ₀ k p (-a' l) j) (nestAngle θ₀ k p (b' l) j) (0 + (k + p * j))
      (w' (0 + (k + p * j))) := by
    rw [hm] at hwN'
    have e : w' (k + p * j) = v :=
      tendsto_nhds_unique (tendsto_dynRay_add_int (θ' := 2 ^ k * θ₀ - a' l) (-m) (by push_cast; ring) hwN'.1) hv₁
    rw [zero_add, e]
    unfold chainSide
    rw [hm, hm, setOf_ptSide_add_int, ← sub_eq_add_neg]
    exact hvx
  rw [← b1'] at h2
  obtain ⟨x, hx, hxc⟩ := h2
  have hx' : PtSide (psiU c) (nestAngle θ₀ k p (-a' l) j) (nestAngle θ₀ k p (b' l) j) (w' 0) x := by
    have hx : PtSide (psiU c) _ _ _ x := hx
    rwa [pow_zero, one_mul, one_mul] at hx
  have hw0 := hw 0 (Nat.zero_le _)
  have hw0' := hw' 0 (Nat.zero_le _)
  rw [pow_zero, one_mul, one_mul] at hw0 hw0'
  have hxo : x ∈ chainSide c (nestAngle θ₀ k p (-a) j) (nestAngle θ₀ k p b j) 0 (w 0) := by
    unfold chainSide
    rw [pow_zero, one_mul, one_mul]
    exact PtSide.mono hψ hcM g1 g4 s3 (tendsto_extRay_of_dynRay hw0'.1) (tendsto_extRay_of_dynRay hw0'.2)
      (tendsto_extRay_of_dynRay hw0.2) hx'
  have exc : x = c := b2 hxo h0 hxc
  subst exc
  have hfin : (tailP (k + p * j + r) q ∪ tailP (k + p * j + r' l) q ∪ Z).Finite :=
    ((finite_tailP _ H.hq).union (finite_tailP _ H.hq)).union I.fin
  refine not_side_of_not_mem_wake l₁ l₂ (by linarith) (by linarith) (hs₁ l) (hs₂ l) hfin (fun c hcM hcW hcE => ?_) hcM hcW
    (fun hcV => hcA (mem_iUnion.2 ⟨l, hcM, subset_closure hcV⟩)) (fun e => hcs ⟨l, e.symm⟩) ?_
    (sideIn_iff_ptSide.2 ⟨_, tendsto_extRay_of_dynRay hw0'.1, tendsto_extRay_of_dynRay hw0'.2, hx'⟩)
  · rw [mem_union, mem_union, not_or, not_or] at hcE
    exact (H.inner_data I hj l hcM hcW hcE.1.1 hcE.2).2 hcE.1.2
  · rw [mem_union, mem_union, not_or, not_or]
    exact ⟨⟨hcT _, hcT _⟩, hcZ⟩

/-- **Open connected neighbourhoods of `c₀`.** -/
theorem exists_open_connected (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y) (I : NestInner θ₀ a b φ₁ φ₂ x₀ k q a' b' r' Z) {c₀ : ℂ}
    (hc₀ : Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀)) (hne : c₀ ≠ x₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ c₀ ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c₀ ε := by
  obtain ⟨j, hj, hball⟩ := H.shrink hc₀ hne (lt_min hε (dist_pos.2 hne.symm))
  obtain ⟨s1, s2, s3⟩ := H.mem_sector j
  have hyb : y j ∈ ball c₀ (min ε (dist x₀ c₀)) :=
    hball ⟨mem_mandelbrot_of_tendsto (H.ray₁ j hj), root_mem_closure_wake (H.ray₁ j hj) (by linarith) s3⟩
  have hyx : y j ≠ x₀ := by
    intro e
    rw [e, mem_ball] at hyb
    exact lt_irrefl _ (hyb.trans_le (min_le_right _ _))
  have h0 := H.mem_W hc₀ hne hj
  have hU : W θ₀ a b k p y j ∩ ball c₀ ε ∩ MandelbrotSet = MandelbrotSet ∩ W θ₀ a b k p y j :=
    Subset.antisymm (fun c hc => ⟨hc.2, hc.1.1⟩) fun c hc =>
      ⟨⟨hc.2, ball_subset_ball (min_le_left _ _) (hball ⟨hc.1, subset_closure hc.2⟩)⟩, hc.1⟩
  refine ⟨W θ₀ a b k p y j ∩ ball c₀ ε, (isOpen_wake (H.ray₁ j hj) (H.ray₂ j hj)).inter isOpen_ball, ⟨h0, mem_ball_self hε⟩, ?_,
    inter_subset_right⟩
  rw [hU]
  exact ⟨⟨c₀, mem_mandelbrot_of_tendsto hc₀, h0⟩, H.isPreconnected_inter I hj hyx⟩

/-- **Lemma T at `c₀`**, from a nest with inner pairs. -/
theorem nonempty_parameterRealization (H : RayNest θ₀ a b φ₁ φ₂ x₀ k p r q J y)
    (I : NestInner θ₀ a b φ₁ φ₂ x₀ k q a' b' r' Z) {c₀ : ℂ} (hc₀ : Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀)) (hne : c₀ ≠ x₀)
    (B : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ B) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis (H.exists_open_connected I hc₀ hne) B

end RayNest

end

end MLC.Quadratic

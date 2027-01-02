module

public import MlcTwoPoint.Mandelbrot
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.Analysis.Complex.Conformal.Montel.Basic
public import TauCeti.Analysis.Complex.Conformal.SquareRoots
public import TauCeti.Analysis.Complex.Conformal.Vitali

/-! # Periodic orbits expand outside the Mandelbrot set

Section 3.3 of the preprint uses that for `b ∉ M` the periodic orbits of `z ↦ z ^ 2 + b` expand
exponentially in their period, so that the satellite test domains eventually omit `b`.

The proof here is elementary. On a disc that misses the postcritical orbit every iterate has
holomorphic inverse branches. Montel's and Vitali's theorems then show that the filled Julia set
`J` has empty interior, that `2 ≤ ‖(f_b^N)'‖` on `J` for some `N`, and hence the expansion. -/

public section

open Set Metric Filter Topology Complex
open MlcTwoPoint

namespace TwoPoint

/-- The quadratic polynomial `f_b(z) = z ^ 2 + b`. -/
abbrev quad (b : ℂ) : ℂ → ℂ := fun z => z ^ 2 + b

variable {b : ℂ}

lemma differentiable_quad_iterate (n : ℕ) : Differentiable ℂ ((quad b)^[n]) :=
  (show Differentiable ℂ (quad b) by unfold quad; fun_prop).iterate n

lemma deriv_quad_iterate_add (m n : ℕ) (z : ℂ) :
    deriv ((quad b)^[m + n]) z =
      deriv ((quad b)^[m]) ((quad b)^[n] z) * deriv ((quad b)^[n]) z := by
  rw [Function.iterate_add]
  exact deriv_comp z (differentiable_quad_iterate m _) (differentiable_quad_iterate n _)

/-! ## The filled Julia set -/

/-- An orbit that leaves the disc of this radius escapes. -/
noncomputable def radius (b : ℂ) : ℝ := max 3 ‖b‖

lemma three_le_radius : 3 ≤ radius b := le_max_left _ _

lemma two_pow_mul_le {z : ℂ} (hz : radius b < ‖z‖) (n : ℕ) :
    2 ^ n * ‖z‖ ≤ ‖(quad b)^[n] z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : radius b < ‖(quad b)^[n] z‖ :=
      hz.trans_le ((le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ one_le_two)).trans ih)
    have h2 : 2 * ‖(quad b)^[n] z‖ ≤ ‖quad b ((quad b)^[n] z)‖ := by
      set w := (quad b)^[n] z
      have h3 : ‖w‖ ^ 2 - ‖b‖ ≤ ‖w ^ 2 + b‖ := by
        have := norm_sub_norm_le (w ^ 2) (-b)
        simpa [norm_pow, sub_neg_eq_add] using this
      have h4 : (3 : ℝ) ≤ ‖w‖ := three_le_radius.trans h1.le
      have h5 : ‖b‖ ≤ ‖w‖ := (le_max_right _ _).trans h1.le
      nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg w)]
    rw [Function.iterate_succ_apply', pow_succ]
    linarith

/-- The filled Julia set of `f_b`: the points whose orbits stay in the disc of `radius b`. -/
def julia (b : ℂ) : Set ℂ := {z | ∀ n, ‖(quad b)^[n] z‖ ≤ radius b}

lemma julia_subset_closedBall : julia b ⊆ closedBall 0 (radius b) :=
  fun z hz => by simpa using hz 0

lemma isCompact_julia : IsCompact (julia b) := by
  refine (isCompact_closedBall 0 (radius b)).of_isClosed_subset ?_ julia_subset_closedBall
  have : julia b = ⋂ n, {z | ‖(quad b)^[n] z‖ ≤ radius b} := by ext; simp [julia]
  rw [this]
  exact isClosed_iInter fun n =>
    isClosed_le (differentiable_quad_iterate n).continuous.norm continuous_const

/-- An orbit that is bounded at arbitrarily late times lies in the filled Julia set. -/
lemma mem_julia_of_frequently {z : ℂ} {C : ℝ} (h : ∀ N, ∃ n ≥ N, ‖(quad b)^[n] z‖ ≤ C) :
    z ∈ julia b := by
  intro m
  by_contra! hm
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨n, hn, hn'⟩ := h (m + k)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 := two_pow_mul_le hm (k + j)
  rw [← Function.iterate_add_apply, show k + j + m = m + k + j by ring] at h1
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ (k + j) := pow_le_pow_right₀ one_le_two (by omega)
  have h3 : (1 : ℝ) ≤ ‖(quad b)^[m] z‖ := by
    linarith [three_le_radius (b := b)]
  nlinarith [mul_le_mul h2 h3 zero_le_one (by positivity : (0 : ℝ) ≤ 2 ^ (k + j))]

lemma iterate_mem_julia {z : ℂ} (hz : z ∈ julia b) (n : ℕ) : (quad b)^[n] z ∈ julia b :=
  fun m => by rw [← Function.iterate_add_apply]; exact hz _

lemma mem_julia_of_iterate_mem {z : ℂ} {n : ℕ} (h : (quad b)^[n] z ∈ julia b) : z ∈ julia b :=
  mem_julia_of_frequently (C := radius b) fun N =>
    ⟨N + n, by omega, by rw [Function.iterate_add_apply]; exact h N⟩

lemma mem_julia_of_isPeriodic {z : ℂ} {n : ℕ} (hn : 1 ≤ n) (h : (quad b)^[n] z = z) :
    z ∈ julia b :=
  mem_julia_of_frequently (C := ‖z‖) fun N => ⟨n * N, Nat.le_mul_of_pos_left N hn, by
    rw [Function.iterate_mul, Function.iterate_fixed h]⟩

lemma zero_notMem_julia (hb : b ∉ Mset) : (0 : ℂ) ∉ julia b := fun h =>
  hb (show Bornology.IsBounded (range (orb b)) from
    isBounded_iff_forall_norm_le.2 ⟨radius b, by rintro _ ⟨n, rfl⟩; exact h n⟩)

/-- The postcritical orbit stays a definite distance from the filled Julia set. -/
lemma exists_disc_avoiding (hb : b ∉ Mset) :
    ∃ r > 0, ∀ w ∈ julia b, ∀ i ≥ 1, orb b i ∉ ball w r := by
  obtain ⟨N, hN⟩ : ∃ N, radius b < ‖orb b N‖ := by
    have := zero_notMem_julia hb
    simp only [julia, mem_ofPred_eq, not_forall, not_le] at this
    exact this
  set S : Set ℂ := orb b '' Icc 1 N with hS
  have hdis : Disjoint (julia b) S := by
    rw [disjoint_right]
    rintro _ ⟨i, -, rfl⟩ hi
    exact zero_notMem_julia hb (mem_julia_of_iterate_mem (n := i) hi)
  obtain ⟨δ, hδ, h⟩ := hdis.exists_thickenings isCompact_julia
    ((finite_Icc 1 N).image _).isClosed
  refine ⟨min δ 1, lt_min hδ one_pos, fun w hw i hi hmem => ?_⟩
  rw [mem_ball] at hmem
  rcases le_or_gt i N with hiN | hiN
  · have hiS : orb b i ∈ S := ⟨i, ⟨hi, hiN⟩, rfl⟩
    exact disjoint_left.1 h
      (mem_thickening_iff.2 ⟨w, hw, hmem.trans_le (min_le_left _ _)⟩)
      (mem_thickening_iff.2 ⟨_, hiS, by rwa [dist_self]⟩)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hiN
    have h1 := two_pow_mul_le hN (k + 1)
    rw [show orb b (N + k + 1) = (quad b)^[k + 1] (orb b N) by
      rw [show N + k + 1 = (k + 1) + N by ring]
      exact orb_add (k + 1) N] at hmem
    have h2 : (2 : ℝ) ≤ 2 ^ (k + 1) := le_self_pow₀ one_le_two (by omega)
    have h3 := julia_subset_closedBall hw
    rw [mem_closedBall_zero_iff] at h3
    rw [dist_eq_norm] at hmem
    have h4 := norm_sub_norm_le ((quad b)^[k + 1] (orb b N)) w
    have h5 : 2 * ‖orb b N‖ ≤ 2 ^ (k + 1) * ‖orb b N‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    linarith [three_le_radius (b := b), min_le_right δ 1]

/-! ## Inverse branches and the open mapping estimate -/

/-- On a disc that misses the postcritical orbit, every preimage of the centre under `f_b^n`
extends to a holomorphic inverse branch. -/
lemma exists_inverseBranch {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : ∀ i ≥ 1, orb b i ∉ ball w r) :
    ∀ (n : ℕ) (z : ℂ), (quad b)^[n] z = w → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball w r) ∧
      g w = z ∧ ∀ u ∈ ball w r, (quad b)^[n] (g u) = u
  | 0, _, h => ⟨id, differentiableOn_id, h.symm, fun _ _ => rfl⟩
  | n + 1, z, h => by
    obtain ⟨g, hg, hgw, hgu⟩ := exists_inverseBranch hr hw n (quad b z) h
    have hsc : IsSimplyConnected (ball w r) := by
      have := (convex_ball w r).contractibleSpace ⟨w, mem_ball_self hr⟩
      exact inferInstanceAs (SimplyConnectedSpace (ball w r))
    have h0 : (0 : ℂ) ∉ (fun u => g u - b) '' ball w r := by
      rintro ⟨u, hu, hu0⟩
      have h1 : (quad b)^[n] b = u := by
        have := hgu u hu
        rwa [sub_eq_zero.1 hu0] at this
      refine hw (n + 1) (by omega) ?_
      have h2 : orb b (n + 1) = (quad b)^[n] b := by
        rw [show orb b (n + 1) = (quad b)^[n] (orb b 1) from orb_add n 1, orb_one]
      rwa [h2, h1]
    obtain ⟨s, hs, hsq⟩ := (hsc.hasHolomorphicSquareRoots isOpen_ball).exists_differentiableOn_sq_eq
      (hg.sub_const b) h0
    obtain ⟨t, ht, htq, htw⟩ : ∃ t : ℂ → ℂ, DifferentiableOn ℂ t (ball w r) ∧
        (∀ u ∈ ball w r, t u ^ 2 = g u - b) ∧ t w = z := by
      have h1 : s w ^ 2 = z ^ 2 := by
        rw [show s w ^ 2 = g w - b from hsq (mem_ball_self hr), hgw]
        simp [quad]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
      · exact ⟨s, hs, fun u hu => hsq hu, h2⟩
      · exact ⟨-s, hs.neg, fun u hu => by rw [Pi.neg_apply, neg_sq]; exact hsq hu,
          by rw [Pi.neg_apply, h2, neg_neg]⟩
    refine ⟨t, ht, htw, fun u hu => ?_⟩
    rw [Function.iterate_succ_apply,
      show quad b (t u) = g u by rw [show quad b (t u) = t u ^ 2 + b from rfl, htq u hu]; ring]
    exact hgu u hu

/-- A holomorphic map of a disc whose derivative at the centre is bounded below covers a disc of
definite radius. -/
lemma ball_subset_image_of_le_norm_deriv {g : ℂ → ℂ} {w : ℂ} {r M a : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (ball w r)) (hM : ∀ u ∈ ball w r, ‖g u - g w‖ ≤ M)
    (ha : 0 < a) (hda : a ≤ ‖deriv g w‖) :
    ball (g w) ((r * a) ^ 2 / (16 * M)) ⊆ g '' ball w (r / 2) := by
  set G : ℂ → ℂ := fun ζ => g (w + r * ζ) - g w with hG
  have hmaps : MapsTo (fun ζ : ℂ => w + r * ζ) (ball 0 1) (ball w r) := fun ζ hζ => by
    rw [mem_ball_zero_iff] at hζ
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    nlinarith
  have hGd : DifferentiableOn ℂ G (ball 0 1) := (hg.comp (by fun_prop) hmaps).sub_const _
  have hG0 : G 0 = 0 := by simp [G]
  have hGM : MapsTo G (ball 0 1) (closedBall (G 0) M) := fun ζ hζ => by
    rw [hG0, mem_closedBall_zero_iff]; exact hM _ (hmaps hζ)
  have hdG : deriv G 0 = r * deriv g w := by
    have h1 : HasDerivAt (fun ζ : ℂ => w + r * ζ) r 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add w
    have h2 : HasDerivAt g (deriv g w) (w + r * 0) := by
      rw [mul_zero, add_zero]
      exact (hg.differentiableAt (ball_mem_nhds w hr)).hasDerivAt
    exact ((h2.comp 0 h1).sub_const (g w)).deriv.trans (mul_comm _ _)
  set A := ‖deriv G 0‖ with hA
  have hAra : r * a ≤ A := by
    rw [hA, hdG, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hda hr.le
  have hA0 : 0 < A := (mul_pos hr ha).trans_le hAra
  have hAM : A ≤ M := by
    simpa using Complex.norm_deriv_le_div_of_mapsTo_ball hGd hGM one_pos
  have hM0 : 0 < M := hA0.trans_le hAM
  set K := dslope G 0 with hK
  have hKd : DifferentiableOn ℂ K (ball 0 1) :=
    (differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hGd
  have hKM : ∀ ζ ∈ ball (0 : ℂ) 1, ‖K ζ‖ ≤ M := fun ζ hζ => by
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hGd hGM hζ
  have hK0 : K 0 = deriv G 0 := dslope_same _ _
  have hK2 : ∀ ζ ∈ ball (0 : ℂ) 1, ‖dslope K 0 ζ‖ ≤ 2 * M := fun ζ hζ => by
    have h1 : MapsTo K (ball 0 1) (closedBall (K 0) (2 * M)) := fun x hx => by
      rw [mem_closedBall_iff_norm]
      exact (norm_sub_le _ _).trans (by linarith [hKM x hx, hKM 0 (mem_ball_self one_pos)])
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hKd h1 hζ
  set t := A / (4 * M) with ht
  have ht0 : 0 < t := by positivity
  have ht4 : t ≤ 1 / 4 := by
    rw [ht, div_le_iff₀ (by positivity)]; linarith
  have hsub : closedBall (0 : ℂ) t ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  have hsphere : ∀ ζ ∈ sphere (0 : ℂ) t, A ^ 2 / (8 * M) ≤ ‖G ζ - G 0‖ := fun ζ hζ => by
    have hζt : ‖ζ‖ = t := by simpa using hζ
    have hζ1 : ζ ∈ ball (0 : ℂ) 1 := hsub (sphere_subset_closedBall hζ)
    have h1 : G ζ = ζ * K ζ := by
      have := sub_smul_dslope G 0 ζ
      rw [sub_zero, hG0, sub_zero, smul_eq_mul] at this
      exact this.symm
    have h2 : K ζ = deriv G 0 + ζ * dslope K 0 ζ := by
      have := sub_smul_dslope K 0 ζ
      rw [sub_zero, smul_eq_mul, hK0] at this
      rw [this]; ring
    have h3 : A - t * (2 * M) ≤ ‖K ζ‖ := by
      rw [h2]
      have h4 := norm_sub_norm_le (deriv G 0) (-(ζ * dslope K 0 ζ))
      rw [norm_neg, sub_neg_eq_add, norm_mul, hζt] at h4
      have h5 := mul_le_mul_of_nonneg_left (hK2 ζ hζ1) ht0.le
      linarith
    rw [hG0, sub_zero, h1, norm_mul, hζt]
    have h4 : t * (2 * M) = A / 2 := by rw [ht]; field_simp; ring
    have h5 : A ^ 2 / (8 * M) = t * (A / 2) := by rw [ht]; field_simp; ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
  have hne : ∃ᶠ ζ in 𝓝 (0 : ℂ), G ζ ≠ G 0 := by
    intro h
    have h1 : G =ᶠ[𝓝 0] fun _ => G 0 := h.mono fun ζ hζ => not_not.1 hζ
    have h2 : deriv G 0 = 0 := by rw [h1.deriv_eq, deriv_const]
    exact hA0.ne' (by rw [hA, h2, norm_zero])
  have hcov := DiffContOnCl.ball_subset_image_closedBall
    (show DiffContOnCl ℂ G (ball 0 t) from
      ⟨hGd.mono (ball_subset_closedBall.trans hsub),
        hGd.continuousOn.mono (closure_ball_subset_closedBall.trans hsub)⟩) ht0 hsphere hne
  intro v hv
  have hv' : v - g w ∈ ball (G 0) (A ^ 2 / (8 * M) / 2) := by
    rw [hG0, mem_ball_zero_iff]
    rw [mem_ball_iff_norm] at hv
    refine hv.trans_le ?_
    rw [show A ^ 2 / (8 * M) / 2 = A ^ 2 / (16 * M) by ring]
    gcongr
  obtain ⟨ζ, hζ, hζv⟩ := hcov hv'
  have hζt : ‖ζ‖ ≤ t := by simpa using hζ
  refine ⟨w + r * ζ, ?_, ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    nlinarith
  · have : g (w + r * ζ) - g w = v - g w := hζv
    linear_combination this

/-! ## Expansion -/

/-- **Outside `M` periodic orbits expand exponentially.** -/
theorem le_norm_deriv_of_isPeriodic (hb : b ∉ Mset) :
    ∃ N : ℕ, 0 < N ∧ ∃ c > (0 : ℝ), ∀ n z, (quad b)^[n] z = z →
      c * 2 ^ (n / N) ≤ ‖deriv ((quad b)^[n]) z‖ := by
  obtain ⟨r, hr, havoid⟩ := exists_disc_avoiding hb
  set R := radius b with hR
  have hR3 : 3 ≤ R := three_le_radius
  set c₀ := r / (2 * (R + r)) with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  set ρ := (r * (1 / 2)) ^ 2 / (16 * (2 * (R + r))) with hρ
  have hρ0 : 0 < ρ := by positivity
  have branch : ∀ n, ∀ z ∈ julia b, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (ball ((quad b)^[n] z) r) ∧ g ((quad b)^[n] z) = z ∧
      (∀ u ∈ ball ((quad b)^[n] z) r, (quad b)^[n] (g u) = u) ∧
      (∀ u ∈ ball ((quad b)^[n] z) r, ‖g u‖ ≤ R + r) ∧
      deriv g ((quad b)^[n] z) * deriv ((quad b)^[n]) z = 1 := by
    intro n z hz
    have hw : (quad b)^[n] z ∈ julia b := iterate_mem_julia hz n
    obtain ⟨g, hg, hgw, hgu⟩ := exists_inverseBranch hr (havoid _ hw) n z rfl
    have hbd : ∀ u ∈ ball ((quad b)^[n] z) r, ‖g u‖ ≤ R + r := by
      intro u hu
      have h1 : ‖u‖ < R + r := by
        have h2 := julia_subset_closedBall hw
        rw [mem_closedBall_zero_iff] at h2
        rw [mem_ball_iff_norm] at hu
        linarith [norm_le_norm_add_norm_sub' u ((quad b)^[n] z)]
      by_contra! h2
      have h3 := two_pow_mul_le (b := b) (z := g u) (by linarith) n
      rw [hgu u hu] at h3
      have h4 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      nlinarith [mul_le_mul_of_nonneg_right h4 (norm_nonneg (g u))]
    refine ⟨g, hg, hgw, hgu, hbd, ?_⟩
    have h1 : (quad b)^[n] ∘ g =ᶠ[𝓝 ((quad b)^[n] z)] id :=
      eventually_of_mem (ball_mem_nhds _ hr) hgu
    have h2 := h1.deriv_eq
    rw [deriv_comp _ (differentiable_quad_iterate n _)
      (hg.differentiableAt (ball_mem_nhds _ hr)), deriv_id, hgw] at h2
    rw [mul_comm]; exact h2
  have low : ∀ n, ∀ z ∈ julia b, c₀ ≤ ‖deriv ((quad b)^[n]) z‖ := by
    intro n z hz
    obtain ⟨g, hg, -, -, hbd, h1⟩ := branch n z hz
    have h2 : ‖deriv g ((quad b)^[n] z)‖ ≤ 2 * (R + r) / r := by
      refine Complex.norm_deriv_le_div_of_mapsTo_ball hg (fun u hu => ?_) hr
      rw [mem_closedBall_iff_norm]
      exact (norm_sub_le _ _).trans (by linarith [hbd u hu, hbd _ (mem_ball_self hr)])
    have h3 := congrArg norm h1
    rw [norm_mul, norm_one] at h3
    have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (deriv ((quad b)^[n]) z))
    rw [h3, div_mul_eq_mul_div, le_div_iff₀ hr] at h4
    rw [hc₀def, div_le_iff₀ (by positivity)]
    linarith
  have cover : ∀ n, ∀ z ∈ julia b, ‖deriv ((quad b)^[n]) z‖ ≤ 2 →
      ∀ v ∈ ball z ρ, ‖(quad b)^[n] v‖ ≤ R + r := by
    intro n z hz hd v hv
    obtain ⟨g, hg, hgw, hgu, hbd, h1⟩ := branch n z hz
    set w := (quad b)^[n] z with hw
    have h2 : 1 / 2 ≤ ‖deriv g w‖ := by
      have h3 := congrArg norm h1
      rw [norm_mul, norm_one] at h3
      have := mul_le_mul_of_nonneg_left hd (norm_nonneg (deriv g w))
      linarith
    have h4 := ball_subset_image_of_le_norm_deriv (M := 2 * (R + r)) hr hg
      (fun u hu => (norm_sub_le _ _).trans (by linarith [hbd u hu, hbd _ (mem_ball_self hr)]))
      (by norm_num : (0 : ℝ) < 1 / 2) h2
    rw [hgw] at h4
    obtain ⟨u, hu, rfl⟩ := h4 hv
    have hu' : u ∈ ball w r := ball_subset_ball (by linarith) hu
    rw [hgu u hu']
    have h5 := julia_subset_closedBall (iterate_mem_julia hz n)
    rw [mem_closedBall_zero_iff] at h5
    rw [mem_ball_iff_norm] at hu'
    linarith [norm_le_norm_add_norm_sub' u w]
  have noInterior : ∀ u s, 0 < s → ¬ ball u s ⊆ julia b := by
    intro u s hs hsub
    set F : ℕ → ℂ → ℂ := fun n => (quad b)^[n] with hF
    have hFd : ∀ n, ∀ U : Set ℂ, DifferentiableOn ℂ (F n) U :=
      fun n U => (differentiable_quad_iterate n).differentiableOn
    have hbd : TauCeti.IsLocallyBoundedOn F (ball u s) :=
      TauCeti.isLocallyBoundedOn_def.2 fun K hK _ => ⟨R, fun n z hz => hsub (hK hz) n⟩
    obtain ⟨φ, h, hφ, -, hconv⟩ := TauCeti.montel (F := F) isOpen_ball (fun n => hFd n _) hbd
    have hu : u ∈ ball u s := mem_ball_self hs
    have hder : c₀ ≤ ‖deriv h u‖ := by
      have h1 := (hconv.deriv (Eventually.of_forall fun n => hFd _ _) isOpen_ball).tendsto_at hu
      exact ge_of_tendsto' h1.norm fun k => low _ u (hsub hu)
    set n : ℕ → ℕ := fun k => φ (k * k) with hn
    set m : ℕ → ℕ := fun k => n (k + 1) - n k with hm
    have hnm : ∀ k, n (k + 1) = m k + n k := fun k => by
      have : n k < n (k + 1) := hφ (by nlinarith)
      simp only [m]; omega
    have hmtop : Tendsto m atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_id
      have h1 := hφ.add_le_nat (2 * k + 1) (k * k)
      rw [show 2 * k + 1 + k * k = (k + 1) * (k + 1) by ring] at h1
      simp only [m, n, id]; omega
    have hnn : Tendsto (fun k : ℕ => k * k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_self k) tendsto_id
    have hunif : TendstoUniformlyOn (fun k => F (n k)) h atTop (closedBall u (s / 2)) := by
      have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hconv
        (closedBall u (s / 2)) (closedBall_subset_ball (by linarith)) (isCompact_closedBall _ _)
      rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
      exact fun ε hε => hnn.eventually (h1 ε hε)
    have hw : Tendsto (fun k => F (n k) u) atTop (𝓝 (h u)) :=
      hunif.tendsto_at (mem_closedBall_self (by linarith))
    set ρ₁ := (s * c₀) ^ 2 / (16 * (2 * R)) with hρ₁
    have hρ₁0 : 0 < ρ₁ := by
      have : 0 < R := by linarith
      positivity
    have hcov : ∀ k, ball (F (n k) u) ρ₁ ⊆ F (n k) '' ball u (s / 2) := fun k =>
      ball_subset_image_of_le_norm_deriv (M := 2 * R) hs (hFd _ _)
        (fun v hv => (norm_sub_le _ _).trans (by
          have h1 : ‖F (n k) v‖ ≤ R := hsub hv (n k)
          have h2 : ‖F (n k) u‖ ≤ R := hsub hu (n k)
          linarith)) hc₀ (low _ u (hsub hu))
    set P : ℂ → Prop := fun v => Tendsto (fun k => F (m k) v) atTop (𝓝 v) with hP
    have hP0 : ∀ v ∈ ball (h u) (ρ₁ / 2), P v := by
      intro v hv
      show Tendsto (fun k => F (m k) v) atTop (𝓝 v)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 : ∀ᶠ k in atTop, ∀ x ∈ closedBall u (s / 2), dist (h x) (F (n k) x) < ε / 2 :=
        Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε)
      have h2 : ∀ᶠ k in atTop, dist (F (n k) u) (h u) < ρ₁ / 2 :=
        Metric.tendsto_nhds.1 hw _ (half_pos hρ₁0)
      filter_upwards [h1, h2, (tendsto_add_atTop_nat 1).eventually h1] with k k1 k2 k3
      have hv' : v ∈ ball (F (n k) u) ρ₁ := by
        rw [mem_ball] at hv ⊢
        linarith [dist_triangle_right v (F (n k) u) (h u)]
      obtain ⟨x, hx, hxv⟩ := hcov k hv'
      have hx' : x ∈ closedBall u (s / 2) := ball_subset_closedBall hx
      have h4 : F (m k) v = F (n (k + 1)) x := by
        simp only [F] at hxv ⊢
        rw [hnm k, Function.iterate_add_apply, hxv]
      rw [h4]
      calc dist (F (n (k + 1)) x) v = dist (F (n (k + 1)) x) (F (n k) x) := by rw [hxv]
        _ ≤ dist (h x) (F (n (k + 1)) x) + dist (h x) (F (n k) x) := dist_triangle_left _ _ _
        _ < ε := by linarith [k1 x hx', k3 x hx']
    have hPJ : ∀ v, P v → v ∈ julia b := fun v hv => by
      refine mem_julia_of_frequently (C := ‖v‖ + 1) fun N => ?_
      have h1 : ∀ᶠ k in atTop, ‖F (m k) v‖ ≤ ‖v‖ + 1 := by
        filter_upwards [Metric.tendsto_nhds.1 hv 1 one_pos] with k hk
        rw [dist_eq_norm] at hk
        linarith [norm_le_norm_add_norm_sub' (F (m k) v) v]
      obtain ⟨k, hk1, hk2⟩ := (h1.and (hmtop.eventually_ge_atTop N)).exists
      exact ⟨m k, hk2, hk1⟩
    have hacc : ∀ (x : ℂ) (δ : ℝ), 0 < δ → AccPt x (𝓟 (ball x δ)) := fun x δ hδ =>
      accPt_iff_frequently_nhdsNE.2
        (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds x hδ)).frequently
    have spread : ∀ w ε, 0 < ε → (∀ v ∈ ball w ε, P v) → ∀ v ∈ ball w ρ, P v := by
      intro w ε hε hPw v hv
      have hJ : ball w ε ⊆ julia b := fun x hx => hPJ x (hPw x hx)
      have hlb : TauCeti.IsLocallyBoundedOn (fun k => F (m k)) (ball w ε) :=
        TauCeti.isLocallyBoundedOn_def.2 fun K hK _ => ⟨R, fun k z hz => hJ (hK hz) (m k)⟩
      obtain ⟨q, -, hqid, hconv'⟩ := TauCeti.vitali_of_tendsto (F := fun k => F (m k))
        (A := ball w ε) (g := id) isOpen_ball (convex_ball w ε).isPreconnected
        (fun k => hFd _ _) hlb subset_rfl (mem_ball_self hε) (hacc w ε hε) (fun x hx => hPw x hx)
      have hdw : Tendsto (fun k => deriv (F (m k)) w) atTop (𝓝 1) := by
        have h1 := (hconv'.deriv (Eventually.of_forall fun k => hFd _ _) isOpen_ball).tendsto_at
          (mem_ball_self hε)
        have h2 : deriv q w = 1 := by
          rw [(hqid.eventuallyEq_of_mem (ball_mem_nhds w hε)).deriv_eq, deriv_id]
        rwa [h2] at h1
      have h3 : ∀ᶠ k in atTop, ∀ x ∈ ball w ρ, ‖F (m k) x‖ ≤ R + r := by
        have : ∀ᶠ k in atTop, ‖deriv (F (m k)) w‖ ≤ 2 :=
          hdw.norm.eventually (ge_mem_nhds (by norm_num))
        filter_upwards [this] with k hk
        exact cover _ w (hJ (mem_ball_self hε)) hk
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h3
      have hlb' : TauCeti.IsLocallyBoundedOn (fun k => F (m (k + k₀))) (ball w ρ) :=
        TauCeti.isLocallyBoundedOn_def.2 fun K hK _ =>
          ⟨R + r, fun k z hz => hk₀ _ (by omega) z (hK hz)⟩
      have hAsub : ball w (min ε ρ) ⊆ ball w ρ := ball_subset_ball (min_le_right _ _)
      obtain ⟨q', hq', hq'id, hconv''⟩ := TauCeti.vitali_of_tendsto
        (F := fun k => F (m (k + k₀))) (A := ball w (min ε ρ)) (g := id) isOpen_ball
        (convex_ball w ρ).isPreconnected (fun k => hFd _ _) hlb' hAsub (mem_ball_self hρ0)
        (hacc w _ (lt_min hε hρ0))
        (fun x hx => (hPw x (ball_subset_ball (min_le_left _ _) hx)).comp
          (tendsto_add_atTop_nat k₀))
      have h4 : EqOn q' id (ball w ρ) :=
        (hq'.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
          (convex_ball w ρ).isPreconnected (mem_ball_self hρ0)
          (hq'id.eventuallyEq_of_mem (ball_mem_nhds w (lt_min hε hρ0)))
      have h5 := hconv''.tendsto_at hv
      rw [h4 hv] at h5
      exact (tendsto_add_atTop_iff_nat k₀).1 h5
    set W : Set ℂ := {w | ∀ v ∈ ball w ρ, P v} with hW
    have hW0 : h u ∈ W := spread _ _ (half_pos hρ₁0) hP0
    have hWstep : ∀ w ∈ W, ball w (ρ / 2) ⊆ W := fun w hw w' hw' => by
      refine spread w' (ρ / 2) (half_pos hρ0) fun v hv => hw v ?_
      rw [mem_ball] at hv hw' ⊢
      linarith [dist_triangle v w' w]
    have hWo : IsOpen W := isOpen_iff.2 fun w hw => ⟨ρ / 2, half_pos hρ0, hWstep w hw⟩
    have hWc : IsClosed W := closure_subset_iff_isClosed.1 fun x hx => by
      obtain ⟨w, hw, hd⟩ := Metric.mem_closure_iff.1 hx (ρ / 2) (half_pos hρ0)
      exact hWstep w hw (by rwa [mem_ball])
    have hWu : W = univ := IsClopen.eq_univ ⟨hWc, hWo⟩ ⟨_, hW0⟩
    have hv : ((R + 1 : ℝ) : ℂ) ∈ W := hWu ▸ mem_univ _
    have h6 := julia_subset_closedBall (hPJ _ (hv _ (mem_ball_self hρ0)))
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_of_nonneg (by positivity)] at h6
    linarith
  have expand : ∃ N, 0 < N ∧ ∀ z ∈ julia b, 2 ≤ ‖deriv ((quad b)^[N]) z‖ := by
    by_contra! h
    have h' : ∀ k : ℕ, ∃ z ∈ julia b, ‖deriv ((quad b)^[k + 1]) z‖ ≤ 2 := fun k => by
      obtain ⟨z, hz, hd⟩ := h (k + 1) (by omega)
      exact ⟨z, hz, hd.le⟩
    choose z hz hd using h'
    obtain ⟨z₁, -, φ, hφ, hlim⟩ := isCompact_julia.tendsto_subseq hz
    refine noInterior z₁ (ρ / 2) (half_pos hρ0) fun v hv =>
      mem_julia_of_frequently (C := R + r) fun N => ?_
    have h1 : ∀ᶠ k in atTop, dist (z (φ k)) z₁ < ρ / 2 :=
      Metric.tendsto_nhds.1 hlim _ (half_pos hρ0)
    obtain ⟨k, hk1, hk2⟩ := (h1.and (eventually_ge_atTop N)).exists
    refine ⟨φ k + 1, le_trans hk2 ((hφ.id_le k).trans (Nat.le_succ _)),
      cover _ _ (hz _) (hd _) v ?_⟩
    rw [mem_ball] at hv ⊢
    linarith [dist_triangle_right v (z (φ k)) z₁]
  obtain ⟨N, hN, h2⟩ := expand
  refine ⟨N, hN, min c₀ 1, lt_min hc₀ one_pos, fun n z hz => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hzJ : z ∈ julia b := mem_julia_of_isPeriodic hn hz
  have hpow : ∀ q, ∀ y ∈ julia b, (2 : ℝ) ^ q ≤ ‖deriv ((quad b)^[N * q]) y‖ := by
    intro q
    induction q with
    | zero => intro y _; simp
    | succ q ih =>
      intro y hy
      rw [Nat.mul_succ, deriv_quad_iterate_add, norm_mul, pow_succ]
      exact mul_le_mul (ih _ (iterate_mem_julia hy N)) (h2 y hy) (by positivity) (norm_nonneg _)
  have hsplit : deriv ((quad b)^[n]) z =
      deriv ((quad b)^[n % N]) ((quad b)^[N * (n / N)] z) *
        deriv ((quad b)^[N * (n / N)]) z := by
    rw [← deriv_quad_iterate_add, Nat.mod_add_div]
  rw [hsplit, norm_mul]
  exact mul_le_mul ((min_le_left _ _).trans (low _ _ (iterate_mem_julia hzJ _)))
    (hpow _ z hzJ) (by positivity) (norm_nonneg _)

/-- Along periods `n → ∞` the multipliers of periodic orbits of `f_b`, `b ∉ M`, are eventually
larger than `e ^ β` for every `β = o(n)`. -/
theorem eventually_exp_le_norm_deriv (hb : b ∉ Mset) {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {β : ι → ℝ} (hn : Tendsto n l atTop) (hβ : Tendsto (fun i => β i / n i) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ z, (quad b)^[n i] z = z → Real.exp (β i) ≤ ‖deriv ((quad b)^[n i]) z‖ := by
  obtain ⟨N, hN, c, hc, h⟩ := le_norm_deriv_of_isPeriodic hb
  set κ := Real.log 2 / (2 * N) with hκ
  have hκ0 : 0 < κ := div_pos (Real.log_pos one_lt_two) (by positivity)
  have h1 : ∀ᶠ i in l, β i / n i < κ / 2 := hβ.eventually (gt_mem_nhds (half_pos hκ0))
  have h2 : ∀ᶠ i in l, -(κ / 2) < Real.log c / n i :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)).eventually
      (lt_mem_nhds (by linarith))
  filter_upwards [h1, h2, hn.eventually_ge_atTop N] with i i1 i2 i3 z hz
  refine le_trans ?_ (h _ z hz)
  have hn0 : (0 : ℝ) < n i := by exact_mod_cast hN.trans_le i3
  rw [← Real.exp_log hc, ← Real.exp_log (pow_pos two_pos (n i / N)), ← Real.exp_add,
    Real.exp_le_exp, Real.log_pow]
  rw [div_lt_iff₀ hn0] at i1
  rw [lt_div_iff₀ hn0] at i2
  have h3 : (n i : ℝ) / (2 * N) ≤ (n i / N : ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    have : n i ≤ (n i / N) * (2 * N) := by
      have h4 := Nat.div_add_mod (n i) N
      have h5 := Nat.mod_lt (n i) hN
      have h6 : 1 ≤ n i / N := (Nat.le_div_iff_mul_le hN).2 (by omega)
      nlinarith
    exact_mod_cast this
  have h7 := mul_le_mul_of_nonneg_right h3 (Real.log_pos one_lt_two).le
  have h8 : (n i : ℝ) / (2 * N) * Real.log 2 = κ * n i := by rw [hκ]; ring
  nlinarith

end TwoPoint

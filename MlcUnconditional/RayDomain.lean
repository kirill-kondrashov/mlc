import Mlc.Research.RaySystemWake
import Mlc.Research.PreperiodicTheorem

/-!
# A domain of parameters for a system of rays, bounded by rays of the same period

`exists_domain_of_raySystem` gives a domain `W` of parameters over which finitely many periodic rays move with one pattern. It is a component of an intersection of wakes. Here is the same construction with one more property:

* **`exists_convex_domain`**: an open connected set that meets `W` and contains no point of a parameter ray of an angle fixed by `2^p` is in `W`, where `p` is the common period of the rays.

Reason: the two rays of each wake have angles that are images of the angles of the system. The construction is the one of `Mlc/Research/RaySystemWake.lean`; its statement does not show the angles, so the proof is repeated.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c₀ : ℂ}

/-- A wake whose sector contains no image of the two angles, and whose own angles are fixed by `2^p`. -/
theorem exists_wake_periodic (hc : c₀ ∈ MandelbrotSet) {p : ℕ} (hp : 1 ≤ p) {u u' : ℝ} {w : ℂ} {m m' : ℤ} (hm : (2 : ℝ) ^ p * u = u + m)
    (hm' : (2 : ℝ) ^ p * u' = u' + m') (hne : ∀ l : ℤ, u' ≠ u + l) (hu : Lands c₀ u w) (hu' : Lands c₀ u' w)
    (h0 : ∀ i, (fc c₀)^[i] w ≠ 0) (h1 : ∀ i, (fc c₀)^[i] w ≠ c₀) (hrep : 1 < ‖deriv ((fc c₀)^[p]) w‖) :
    ∃ a b y, a < b ∧ b < a + 1 ∧ Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) ∧ c₀ ∈ wake a b y ∧
      (∀ x, InOrb u u' x → ¬ (a < x ∧ x < b)) ∧ (∃ k : ℤ, (2 : ℝ) ^ p * a = a + k) ∧ ∃ k : ℤ, (2 : ℝ) ^ p * b = b + k := by
  obtain ⟨a, b, v, S, hs, O, hoff⟩ := exists_charPair_off hc hp hm hm' hne hu hu' h0 h1
  obtain ⟨i, rfl⟩ := S.mem
  have hper : ∀ {x : ℝ}, InOrb u u' x → ∃ n : ℤ, (2 : ℝ) ^ p * (2 ^ 0 * x) = 2 ^ 0 * x + n := by
    rintro x ⟨j, l, rfl | rfl⟩
    · exact ⟨2 ^ j * m + (2 ^ p - 1) * l, by push_cast; linear_combination (2 : ℝ) ^ j * hm⟩
    · exact ⟨2 ^ j * m' + (2 ^ p - 1) * l, by push_cast; linear_combination (2 : ℝ) ^ j * hm'⟩
  have hit : ∀ j, (fc c₀)^[j] ((fc c₀)^[i] w) = (fc c₀)^[j + i] w := fun j => (Function.iterate_add_apply _ _ _ _).symm
  have P : PairAngles a b 0 p := ⟨hp, S.lt, by linarith [S.len], hper S.orb₁, hper S.orb₂, O, fun φ h2 h3 j =>
    sameHalf_of_side hc S.land₁ S.land₂ hs O (fun j => by rw [hit]; exact h0 _) h2 h3 j⟩
  have hfix : (fc c₀)^[p] w = w := iterate_fixed_of_landing hc hm hu
  have hr : 1 < ‖deriv ((fc c₀)^[p]) ((fc c₀)^[i] w)‖ := by
    rw [deriv_iterate_cycle hp hfix (fun h => by rw [h, norm_zero] at hrep; linarith)]
    exact hrep
  have good : ∀ {x : ℝ}, Lands c₀ x ((fc c₀)^[i] w) → GoodRay c₀ x 0 p := fun hx =>
    ⟨_, _, by simpa using hx, hr, hx, fun j _ => by rw [hit]; exact h1 _⟩
  obtain ⟨y, h₁, h₂⟩ := P.land_together
  exact ⟨a, b, y, S.lt, by linarith [S.len], h₁, h₂, P.mem_wake_of_sideIn h₁ h₂ hc (good S.land₁) (good S.land₂)
    (sideIn_iff_ptSide.2 ⟨_, tendsto_extRay_of_dynRay S.land₁, tendsto_extRay_of_dynRay S.land₂, hs⟩), hoff, by simpa using hper S.orb₁, by simpa using hper S.orb₂⟩

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {A : I → ℂ}

/-- The property of the domain: open connected sets that meet it and contain no parameter ray of an angle fixed by `2^p` are in it. -/
def RayConvex (W : Set ℂ) (p : ℕ) : Prop :=
  ∀ P : Set ℂ, IsOpen P → IsPreconnected P → (P ∩ W).Nonempty → (∀ ξ r : ℝ, 1 < r → paraRay ξ r ∈ P → ¬ ∃ k : ℤ, (2 : ℝ) ^ p * ξ = ξ + k) → P ⊆ W

/-- **The system of rays over a domain that is bounded by rays of the same period.** -/
theorem exists_convex_domain [Finite I] (hc : c₀ ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c₀ (θ i) (A i)) (hrep : ∀ i, 1 < ‖deriv ((fc c₀)^[p]) (A i)‖) (hcA : ∀ i, A i ≠ c₀)
    (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ l : ℤ, θ j ≠ θ i + l) :
    ∃ (W Y : Set ℂ), IsOpen W ∧ c₀ ∈ W ∧ Y.Finite ∧ closure W ∩ MandelbrotSet ⊆ W ∪ Y ∧
      (∀ y ∈ Y, y ∈ MandelbrotSet ∧ y ∉ W) ∧ (Nonempty I → Y.Nonempty) ∧ RayClosed W ∧
      (∀ c ∈ W, ∃ E A', RaySystem c σ θ E A' ∧ ∀ i j, A' i = A' j ↔ A i = A j) ∧ RayConvex W p := by
  have h₀ := exists_raySystem hc hθ hl hp hrep
  -- the angles are periodic
  have hpow : ∀ (n : ℕ) i, ∃ k : ℤ, θ (σ^[n] i) = 2 ^ n * θ i + k := fun n i => by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ := hθ (σ^[n] i)
      exact ⟨2 * k + k', by rw [Function.iterate_succ_apply', hk', hk]; push_cast; ring⟩
  have hm : ∀ i, ∃ m : ℤ, (2 : ℝ) ^ p * θ i = θ i + m := fun i => by
    obtain ⟨k, hk⟩ := hpow p i
    rw [hper] at hk
    exact ⟨-k, by push_cast; linarith⟩
  have hit : ∀ n i, (fc c₀)^[n] (A i) = A (σ^[n] i) := fun n i => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h₀.fixed, Function.iterate_succ_apply']
  -- a wake for every ray
  have hwake : ∀ i, ∃ a b y, a < b ∧ b < a + 1 ∧ Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) ∧ c₀ ∈ wake a b y ∧
      (∀ (n : ℕ) (l : ℤ), ¬ (a < 2 ^ n * θ i + l ∧ 2 ^ n * θ i + l < b)) ∧ (∃ k : ℤ, (2 : ℝ) ^ p * a = a + k) ∧ ∃ k : ℤ, (2 : ℝ) ^ p * b = b + k := fun i => by
    obtain ⟨j, hj, hne⟩ := htwo i
    obtain ⟨m, hm₁⟩ := hm i
    obtain ⟨m', hm₂⟩ := hm j
    obtain ⟨a, b, y, h1, h2, h3, h4, h5, h6, h7⟩ := exists_wake_periodic hc hp hm₁ hm₂ hne (hl i) (hj ▸ hl j)
      (fun n => by rw [hit]; exact h₀.alpha_ne _) (fun n => by rw [hit]; exact hcA _) (hrep i)
    exact ⟨a, b, y, h1, h2, h3, h4, h5, fun n l => h6 _ ⟨n, l, Or.inl rfl⟩, h7⟩
  choose a b y hab hba h₁ h₂ hcW hoff hpa hpb using hwake
  set V : Set ℂ := ⋂ i, wake (a i) (b i) (y i) with hV
  have hVo : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_wake (h₁ i) (h₂ i)
  have hcV : c₀ ∈ V := mem_iInter.2 hcW
  set W := connectedComponentIn V c₀ with hW
  have hWV : W ⊆ V := connectedComponentIn_subset _ _
  have hcW' : c₀ ∈ W := mem_connectedComponentIn hcV
  have hsec : ∀ c ∈ V, c ∉ MandelbrotSet → ∀ i, c ∈ paraSector (a i) (b i) := fun c hcV hcM i => by
    rw [← wake_diff_M (h₁ i) (h₂ i) (hab i) (hba i)]; exact ⟨mem_iInter.1 hcV i, hcM⟩
  -- the system exists over the intersection of the wakes
  have hex : ∀ c ∈ V, ∃ E A', RaySystem c σ θ E A' := by
    intro c hcV
    by_cases hcM : c ∈ MandelbrotSet
    · have hgood : ∀ i, ∃ z, Lands c (θ i) z ∧ 1 < ‖deriv ((fc c)^[p]) z‖ := fun i => by
        obtain ⟨m, hm₁⟩ := hm i
        have : GoodRay c (θ i) 0 p := by
          by_contra h
          obtain ⟨j, -, hj⟩ := exists_paraRay_of_not_goodRay hcM hp (m := m) (by simpa using hm₁) h
          exact not_mem_wake_of_not_sector (h₁ i) (h₂ i) (hab i) (hba i) (hoff i j) hj (mem_iInter.1 hcV i)
        obtain ⟨z, w, T⟩ := this
        exact ⟨z, by simpa using T.tail, T.rep⟩
      choose A' hA' hr' using hgood
      exact ⟨_, A', exists_raySystem hcM hθ hA' hp hr'⟩
    · rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
      · exact ⟨fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i,
          fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i⟩
      obtain ⟨⟨ξ, r⟩, ⟨-, hr⟩, e⟩ := hsec c hcV hcM i₀
      have hr : 1 < r := hr
      refine exists_raySystem_of_exterior hr e hθ fun i k hk => ?_
      obtain ⟨⟨ξ', r'⟩, ⟨hξ', hr'⟩, e'⟩ := hsec c hcV hcM i
      have hr' : 1 < r' := hr'
      obtain ⟨-, n, hn⟩ := (paraRay_eq_iff' hr' hr).1 (e'.trans e.symm)
      refine hoff i 0 (n - k) ?_
      have e2 : (2 : ℝ) ^ 0 * θ i + ((n - k : ℤ) : ℝ) = ξ' := by push_cast; linarith
      rw [e2]; exact hξ'
  have hpat : ∀ c ∈ W, ∃ E A', RaySystem c σ θ E A' ∧ ∀ i j, A' i = A' j ↔ A i = A j :=
    RaySystem.pattern_of_isPreconnected isPreconnected_connectedComponentIn (fun c hc => hex c (hWV hc)) hcW' h₀
  refine ⟨W, range y, hVo.connectedComponentIn, hcW', finite_range y, ?_, ?_, fun ⟨i⟩ => ⟨_, i, rfl⟩, ?_, hpat, ?_⟩
  · rintro x ⟨hx, hxM⟩
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hxV : x ∈ V := mem_iInter.2 fun i => by
      by_contra hxi
      have hWo := isOpen_wake (h₁ i) (h₂ i)
      have hcl : x ∈ closure (wake (a i) (b i) (y i)) := closure_mono (hWV.trans (iInter_subset _ i)) hx
      exact hcon.2 ⟨i, (frontier_wake_inter_mandelbrot (h₁ i) (h₂ i) ⟨⟨hcl, by rwa [hWo.interior_eq]⟩, hxM⟩).symm⟩
    exact frontier_component_disjoint hVo ⟨hx, by rw [hVo.connectedComponentIn.interior_eq]; exact hcon.1⟩ hxV
  · rintro _ ⟨i, rfl⟩
    exact ⟨mem_mandelbrot_of_tendsto (h₁ i), fun h => wake_subset_compl (mem_iInter.1 (hWV h) i) (Or.inl rfl)⟩
  · intro ξ r r' hr hr' hmem
    have hray : IsPreconnected (paraRay ξ '' Ioi 1) := isPreconnected_Ioi.image _
      (continuousOn_paraRay_joint.comp (f := fun s : ℝ => (ξ, s)) (by fun_prop) fun s hs => hs)
    have hsub : paraRay ξ '' Ioi 1 ⊆ V := by
      rintro _ ⟨s, hs, rfl⟩
      have hs : 1 < s := hs
      refine mem_iInter.2 fun i => paraSector_subset_wake (hab i) (hba i) (mem_mandelbrot_of_tendsto (h₁ i)) ?_
      obtain ⟨⟨ξ', t⟩, ⟨hξ', ht⟩, e⟩ := hsec _ (hWV hmem) (paraRay_mem hr) i
      obtain ⟨-, n, hn⟩ := (paraRay_eq_iff' ht hr).1 e
      refine ⟨(ξ', s), ⟨hξ', hs⟩, ?_⟩
      show paraRay ξ' s = paraRay ξ s
      exact (paraRay_eq_iff' hs hs).2 ⟨rfl, n, hn⟩
    have h1 := hray.subset_connectedComponentIn ⟨r, hr, rfl⟩ hsub ⟨r', hr', rfl⟩
    rwa [← connectedComponentIn_eq hmem] at h1
  · -- an open connected set without the rays of the wakes does not cross their boundary
    rintro P hP hPc ⟨x, hxP, hxW⟩ hno
    have hPV : P ⊆ V := subset_iInter fun i => by
      have hcut : P ⊆ (paraRayGraph (a i) (b i) (y i))ᶜ := fun z hz hzg => by
        have land : ∀ {ξ : ℝ}, Tendsto (paraRay ξ) (𝓝[>] 1) (𝓝 (y i)) → z = y i → ∃ r, 1 < r ∧ paraRay ξ r ∈ P := fun hξ e => by
          obtain ⟨r, h1, h2⟩ := ((hξ.eventually (hP.mem_nhds (e ▸ hz))).and self_mem_nhdsWithin).exists
          exact ⟨r, h2, h1⟩
        rcases hzg with e | ⟨r, hr, e | e⟩
        · obtain ⟨r, h1, h2⟩ := land (h₁ i) e
          exact hno _ _ h1 h2 (hpa i)
        · exact hno _ _ hr (e ▸ hz) (hpa i)
        · exact hno _ _ hr (e ▸ hz) (hpb i)
      have hxi : x ∈ wake (a i) (b i) (y i) := mem_iInter.1 (hWV hxW) i
      have h1 := hPc.subset_connectedComponentIn hxP hcut
      unfold wake at hxi ⊢
      rwa [← connectedComponentIn_eq hxi] at h1
    have h1 := hPc.subset_connectedComponentIn hxP hPV
    rwa [← connectedComponentIn_eq hxW] at h1

end

end MLC.Quadratic

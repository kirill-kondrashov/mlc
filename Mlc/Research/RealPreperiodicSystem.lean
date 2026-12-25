import Mlc.Research.PreperiodicTheorem
import Mlc.Research.RealRaySystem

/-!
# Systems of preperiodic rays that land at real points, for a real parameter

The analogue of `RealRaySystem.lean` for the puzzle of periodic and preperiodic rays. Here `-Γ` may meet `Γ`, so the points at which the pieces of depth `1`
are cut are given as **cuts**: a real point `b` with the pair of rays `±φ`, such that `f` maps the pair into the graph.

* **`Lands.half_real`**: if the ray `2φ` lands at `f(b)`, the signs decide whether the ray `φ` lands at `b` or at `-b`.
* `PreSystem`: a saturated system of preperiodic rays with real landing points, symmetric for the conjugation; `PreSystem.IsCut`.
* `PreSystem.not_mem_piece_one`: a cut between two real points separates their pieces of depth `1`.
* **`PreSystem.closure_piece_disjoint`**: if for every landing point some cut is between it and `t`, the closure of the piece of depth `1` at `t` misses the rays.
* **`PreSystem.parameterRealization_and_repelling`**: Lemma T from the order of the points on the line, and every cycle is repelling.

Step P8 of `docs/plans/preperiodic_rays.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

variable {x : ℝ}

/-! ## The preimage of a landing ray -/

lemma sin_angle_pos {v : ℝ} (h0 : 0 < v) (h1 : v < 1 / 2) : 0 < Real.sin (2 * π * v) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

lemma sin_angle_neg {v : ℝ} (h0 : 1 / 2 < v) (h1 : v < 1) : Real.sin (2 * π * v) < 0 := by
  have := sin_angle_pos (v := v - 1 / 2) (by linarith) (by linarith)
  rw [show 2 * π * (v - 1 / 2) = 2 * π * v - π by ring, Real.sin_sub_pi] at this
  linarith

/-- **The preimage of a landing ray.** Let the preperiodic ray `2φ` land at the real point `a = f(b)`. If the signs of `b` and of the angles fit, the ray `φ`
lands at `b`, and not at `-b`. -/
theorem Lands.half_real (hM : (x : ℂ) ∈ MandelbrotSet) {φ a b : ℝ} (h : Lands (x : ℂ) (2 * φ) a) (hb : b ^ 2 + x = a)
    (hs : 0 < b * (Real.sin (2 * π * φ) * Real.sin (2 * π * (2 * φ)))) {N q : ℕ} (hq : 1 ≤ q)
    (hper : ∃ m : ℤ, (2 : ℝ) ^ q * (2 ^ N * φ) = 2 ^ N * φ + m) : Lands (x : ℂ) φ b := by
  have h1 := exists_lands_of_per hM hq hper
  have h2 := h1.iterate hM 1
  rw [pow_one, Function.iterate_one] at h2
  have h3 : fc (x : ℂ) (lp (x : ℂ) φ) = fc (x : ℂ) (b : ℂ) := by
    rw [tendsto_nhds_unique h2 h, fc_eq, ← hb]; push_cast; ring
  rcases fc_eq_fc_iff.1 h3 with e | e
  · rwa [e] at h1
  · exfalso
    have hb0 : b ≠ 0 := fun e => by rw [e, zero_mul] at hs; exact hs.false
    have hs0 : Real.sin (2 * π * φ) * Real.sin (2 * π * (2 * φ)) ≠ 0 := fun e => by rw [e, mul_zero] at hs; exact hs.false
    have h4 : Lands (x : ℂ) φ ((-b : ℝ) : ℂ) := by rw [e] at h1; push_cast; exact h1
    have := h4.im_sign hM (neg_ne_zero.2 hb0) (left_ne_zero_of_mul hs0) (right_ne_zero_of_mul hs0)
    linarith

/-- The pair of rays at a real point is closed. -/
lemma isClosed_pairSet (hM : (x : ℂ) ∈ MandelbrotSet) {φ q : ℝ} (hl : Lands (x : ℂ) φ q) : IsClosed (pairSet x φ q) := by
  have h := (isInvBottcher_psiU hM).toExt.isClosed_rayGraph (tendsto_extRay_of_dynRay hl) (tendsto_extRay_of_dynRay (hl.conj_real hM))
  convert h using 1
  ext z
  constructor
  · rintro (e | ⟨s, hs, e⟩)
    · exact Or.inl e
    · refine Or.inr ⟨Real.log s, Real.log_pos hs, ?_⟩
      rwa [extRay_eq_dynRay, extRay_eq_dynRay, Real.exp_log (by linarith)]
  · rintro (e | ⟨s, hs, e⟩)
    · exact Or.inl e
    · refine Or.inr ⟨Real.exp s, Real.one_lt_exp_iff.2 hs, ?_⟩
      rwa [extRay_eq_dynRay, extRay_eq_dynRay] at e

/-! ## The systems -/

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {a : I → ℝ} {p l : ℕ}

/-- **A real system of preperiodic rays** of a real `x ∈ M`: all rays are periodic after `l` steps, the landing points are real and not `0`, the periodic
ones are repelling, no ray is on the real line, with a ray its mirror image occurs, and the system is saturated. -/
structure PreSystem (x : ℝ) (σ : I → I) (θ : I → ℝ) (a : I → ℝ) (p l : ℕ) : Prop where
  mem : (x : ℂ) ∈ MandelbrotSet
  angle : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k
  one_le : 1 ≤ p
  pre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i
  lands : ∀ i, Lands (x : ℂ) (θ i) (a i)
  rep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc (x : ℂ))^[p]) (a i)‖
  ne : ∀ i, a i ≠ 0
  sin : ∀ i, Real.sin (2 * π * θ i) ≠ 0
  flip : ∀ i, ∃ j, a j = a i ∧ (∃ k : ℤ, θ j = -θ i + k) ∧ (σ^[p] i = i → σ^[p] j = j)
  sat : Saturated σ θ (fun i => (a i : ℂ))

namespace PreSystem

lemma system [Finite I] (h : PreSystem x σ θ a p l) : RaySystem (x : ℂ) σ θ (fun i s => dynRay (x : ℂ) (θ i) s) (fun i => (a i : ℂ)) :=
  exists_raySystem_of_preperiodic h.mem h.angle h.pre h.lands h.rep fun i => Complex.ofReal_ne_zero.2 (h.ne i)

/-- **A cut**: a real point `b` with the pair of rays `±φ`, such that `f` maps this pair into the graph. -/
def IsCut (x : ℝ) (θ : I → ℝ) (a : I → ℝ) (φ b : ℝ) : Prop :=
  0 < φ ∧ φ < 1 / 2 ∧ Lands (x : ℂ) φ b ∧ ∃ i, a i = b ^ 2 + x ∧ ∃ k : ℤ, 2 * φ = θ i + k

/-- A landing point is a cut. -/
lemma isCut (h : PreSystem x σ θ a p l) {i : I} (h0 : 0 < θ i) (h1 : θ i < 1 / 2) : IsCut x θ a (θ i) (a i) := by
  obtain ⟨k, hk⟩ := h.angle i
  refine ⟨h0, h1, h.lands i, σ i, ?_, -k, by rw [hk]; push_cast; ring⟩
  have h2 := (h.lands i).iterate h.mem 1
  rw [pow_one, Function.iterate_one] at h2
  have h3 := (h.lands (σ i)).add_int (-k)
  rw [hk, show 2 * θ i + (k : ℝ) + ((-k : ℤ) : ℝ) = 2 * θ i by push_cast; ring] at h3
  have h4 := tendsto_nhds_unique h3 h2
  rw [fc_eq] at h4
  exact_mod_cast h4

variable [Finite I] {φ b : ℝ}

/-- The graph meets the real line only at the landing points. -/
lemma real_mem_graph (h : PreSystem x σ θ a p l) {t : ℝ} (ht : (t : ℂ) ∈ sysGraph σ θ (x : ℂ)) : ∃ i, t = a i := by
  rw [h.system.graph_eq] at ht
  obtain ⟨i, e | ⟨s, hs, e⟩⟩ := ht
  · exact ⟨i, Complex.ofReal_injective e⟩
  · have e' : (t : ℂ) = dynRay (x : ℂ) (θ i) s := e
    exact absurd (by rw [← e', Complex.ofReal_im]) (dynRay_im_ne_zero (MLC.Quadratic.conj_real x) h.mem hs (h.sin i))

/-- `f` maps the pair of a cut into the graph. -/
lemma fc_mem_of_cut (h : PreSystem x σ θ a p l) (hC : IsCut x θ a φ b) {z : ℂ} (hz : z ∈ pairSet x φ b) : fc (x : ℂ) z ∈ sysGraph σ θ (x : ℂ) := by
  obtain ⟨-, -, -, i, hi, k, hk⟩ := hC
  have hG : ∀ {s : ℝ}, 1 < s → Real.exp (green_function (x : ℂ) 0) < s := fun hs => by rw [exp_green_zero_of_mem h.mem]; exact hs
  rw [h.system.graph_eq]
  rcases hz with rfl | ⟨s, hs, rfl | rfl⟩
  · exact ⟨i, Or.inl (by show _ = ((a i : ℝ) : ℂ); rw [fc_eq, hi]; push_cast; ring)⟩
  · refine ⟨i, Or.inr ⟨s ^ 2, one_lt_pow₀ hs two_ne_zero, ?_⟩⟩
    rw [fc_dynRay (hG hs), hk]; exact dynRay_add_int _ _ _ (by positivity)
  · obtain ⟨j, -, ⟨m, hm⟩, -⟩ := h.flip i
    refine ⟨j, Or.inr ⟨s ^ 2, one_lt_pow₀ hs two_ne_zero, ?_⟩⟩
    rw [fc_dynRay (hG hs), show 2 * -φ = θ j + ((-k - m : ℤ) : ℝ) by push_cast; linarith]
    exact dynRay_add_int _ _ _ (by positivity)

variable {ρ : ℝ}

/-- A piece of depth `1` is in one component of the complement of the pair of a cut. -/
lemma piece_one_subset (h : PreSystem x σ θ a p l) (hρ : 0 < ρ) (hC : IsCut x θ a φ b) (z : ℂ) :
    (h.system.base hρ).piece 1 z ⊆ connectedComponentIn (pairSet x φ b)ᶜ z := by
  intro w hw
  have hz := (h.system.base hρ).mem_piece_self (connectedComponentIn_nonempty_iff.1 ⟨_, hw⟩)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hz (fun y hy => ?_) hw
  exact fun hp => ((h.system.base hρ).piece_subset_domain 1 z hy).2 (h.fc_mem_of_cut hC hp)

omit [Finite I] in
/-- A cut between two real points separates them. -/
lemma not_mem_component (h : PreSystem x σ θ a p l) (hC : IsCut x θ a φ b) {t u : ℝ} (hb : Btw b t u) :
    (u : ℂ) ∉ connectedComponentIn (pairSet x φ b)ᶜ t := by
  intro hmem
  obtain ⟨h0, h1, hl, -⟩ := hC
  have hO := (isClosed_pairSet h.mem hl).isOpen_compl
  have hJ : JoinedIn (pairSet x φ b)ᶜ (t : ℂ) u := by
    have hpc : IsPathConnected (connectedComponentIn (pairSet x φ b)ᶜ (t : ℂ)) :=
      hO.connectedComponentIn.isConnected_iff_isPathConnected.1 ⟨⟨_, hmem⟩, isPreconnected_connectedComponentIn⟩
    exact (hpc.joinedIn _ (mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩)) _ hmem).mono (connectedComponentIn_subset _ _)
  rcases hb with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact real_pair_separation h.mem h0 h1 hl h2 h3 hJ
  · exact real_pair_separation h.mem h0 h1 hl h2 h3 hJ.symm

/-- **Two real points with a cut between them are in different pieces of depth `1`.** -/
theorem not_mem_piece_one (h : PreSystem x σ θ a p l) (hρ : 0 < ρ) (hC : IsCut x θ a φ b) {t u : ℝ} (hb : Btw b t u) :
    (u : ℂ) ∉ (h.system.base hρ).piece 1 t :=
  fun hm => h.not_mem_component hC hb (h.piece_one_subset hρ hC _ hm)

omit [Finite I] in
/-- A ray of the system, with its landing point, misses the pair of a cut at another point. -/
lemma disjoint_pair (h : PreSystem x σ θ a p l) (hC : IsCut x θ a φ b) {i : I} (hi : a i ≠ b) {s : ℝ} (hs : 1 ≤ s) :
    closeAt (fun s => dynRay (x : ℂ) (θ i) s) (a i) s ∈ (pairSet x φ b)ᶜ := by
  obtain ⟨h0, h1, hl, -⟩ := hC
  have hG0 : green_function (x : ℂ) 0 = 0 := (green_function_eq_zero_iff_mem_K _ 0).2 (zero_mem_K h.mem)
  have hG : ∀ {s : ℝ}, 1 < s → eG (x : ℂ) < s := fun hs => by rw [show eG (x : ℂ) = 1 from exp_green_zero_of_mem h.mem]; exact hs
  have hsin := (sin_angle_pos h0 h1).ne'
  rcases hs.eq_or_lt with e | hs
  · rw [← e, show closeAt (fun s => dynRay (x : ℂ) (θ i) s) (a i : ℂ) 1 = a i by simp [closeAt]]
    exact fun hm => hi (real_mem_pairSet h.mem hsin hm)
  · rw [closeAt_of_ne hs.ne']
    -- a common point gives equal angles
    have key : ∀ ψ : ℝ, Lands (x : ℂ) ψ b → ∀ s', 1 < s' → dynRay (x : ℂ) (θ i) s ≠ dynRay (x : ℂ) ψ s' := fun ψ hψ s' hs' e => by
      obtain ⟨-, k, hk⟩ := dynRay_eq (hG hs) (hG hs') e
      have h2 := hψ.add_int k
      rw [← hk] at h2
      exact hi (Complex.ofReal_injective (tendsto_nhds_unique (h.lands i) h2))
    rintro (e | ⟨s', hs', e | e⟩)
    · exact dynRay_im_ne_zero (MLC.Quadratic.conj_real x) h.mem hs (h.sin i) (by rw [e, Complex.ofReal_im])
    · exact key φ hl s' hs' e
    · exact key (-φ) (hl.conj_real h.mem) s' hs' e

/-- **The closure of a piece of depth `1` misses the rays**, if for every landing point some cut is between it and `t`. -/
theorem closure_piece_disjoint (h : PreSystem x σ θ a p l) (hρ : 0 < ρ) {t : ℝ} (ht : ∀ i, ∃ φ b, IsCut x θ a φ b ∧ Btw b t (a i)) :
    closure ((h.system.base hρ).piece 1 (t : ℂ)) ∩ sysGraph σ θ (x : ℂ) = ∅ := by
  have S := h.system
  refine eq_empty_of_forall_notMem ?_
  rintro g ⟨hg, hgΓ⟩
  -- `g` is on the ray `i`
  obtain ⟨i, s, hs, e⟩ : ∃ i s, 1 ≤ s ∧ closeAt (fun s => dynRay (x : ℂ) (θ i) s) (a i) s = g := by
    rw [S.graph_eq] at hgΓ
    obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hgΓ
    · exact ⟨i, 1, le_rfl, by rw [e]; simp [closeAt]⟩
    · exact ⟨i, s, hs.le, by rw [closeAt_of_ne hs.ne', e]⟩
  obtain ⟨φ, b, hC, hb⟩ := ht i
  have hne : a i ≠ b := by rcases hb with h1 | h1 <;> [exact h1.2.ne'; exact h1.1.ne]
  have hO := (isClosed_pairSet h.mem hC.2.2.1).isOpen_compl
  -- the closed ray `i` is in one component `O` of the complement of the pair
  have h1 : g ∈ connectedComponentIn (pairSet x φ b)ᶜ (a i : ℂ) := by
    refine (isPreconnected_Ici.image _ (continuousOn_closeAt (S.cont i) (S.lands i))).subset_connectedComponentIn
      ⟨1, self_mem_Ici, by simp [closeAt]⟩ ?_ ⟨s, hs, e⟩
    rintro _ ⟨r, hr, rfl⟩
    exact h.disjoint_pair hC hne hr
  obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 hg _ hO.connectedComponentIn h1
  have h3 := h.piece_one_subset hρ hC _ hv2
  refine h.not_mem_component hC hb ?_
  rw [connectedComponentIn_eq h3, ← connectedComponentIn_eq hv1]
  exact mem_connectedComponentIn (h.disjoint_pair hC hne le_rfl |> fun h => by simpa [closeAt] using h)

/-- **Lemma T from the order on the line**, for the puzzle of preperiodic rays, and every cycle is repelling. Let the critical orbit of the real `x` miss the
landing points; for `j ≥ 1` let a cut be between some `z_n` and `z_{n+j}`; and infinitely often let a cut be between `z_n` and every landing point. -/
theorem parameterRealization_and_repelling [Nonempty I] (h : PreSystem x σ θ a p l) (h0 : ∀ n i, rorb x n ≠ a i)
    (hf : ∀ j, 1 ≤ j → ∃ n φ b, IsCut x θ a φ b ∧ Btw b (rorb x n) (rorb x (n + j)))
    (hB : ∀ X, ∃ n, X ≤ n ∧ ∀ i, ∃ φ b, IsCut x θ a φ b ∧ Btw b (rorb x n) (a i)) :
    (∀ bud : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud)) ∧ AllCyclesRepelling (x : ℂ) := by
  have hy : ∀ N, (0 : ℂ) ∈ (h.system.base one_pos).domain N := fun N => by
    refine PuzzleBase.mem_domain_of_mem_K _ (zero_mem_K h.mem) fun hm => ?_
    rw [iterate_eq_rorb] at hm
    obtain ⟨i, hi⟩ := h.real_mem_graph hm
    exact h0 N i hi
  have htwo : ∀ i, σ^[p] i = i → ∃ j, σ^[p] j = j ∧ (a j : ℂ) = a i ∧ ∀ l : ℤ, θ j ≠ θ i + l := fun i hi => by
    obtain ⟨j, hj, ⟨k, hk⟩, hj'⟩ := h.flip i
    refine ⟨j, hj' hi, by rw [hj], fun l hl => h.sin i (Real.sin_eq_zero_iff.2 ⟨k - l, ?_⟩)⟩
    have : 2 * θ i = k - l := by linarith
    push_cast; linear_combination (-π) * this
  have hne : ∀ i, (a i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (h.ne i)
  have hfin : ∀ j, 1 ≤ j → ∃ n, (fc (x : ℂ))^[j] 0 ∉ (h.system.base one_pos).piece n 0 := fun j hj => by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, φ, b, hC, hb⟩ := hf j hj
    refine h.not_mem_piece_one one_pos hC hb ?_
    have := (h.system.base one_pos).image_piece_iterate_le (Nat.le_add_left n 1) (hy (1 + n)) ▸ mem_image_of_mem _ (hcon (1 + n))
    rw [Nat.add_sub_cancel] at this
    rwa [← Function.iterate_add_apply, iterate_eq_rorb, iterate_eq_rorb] at this
  have hgood : ¬ CriticalTrapped (h.system.base one_pos) := by
    rw [not_criticalTrapped_iff]
    intro X
    obtain ⟨n, hn, hb⟩ := hB X
    exact ⟨n, hn, by rw [iterate_eq_rorb]; exact h.closure_piece_disjoint one_pos hb⟩
  exact ⟨nonempty_parameterRealization_of_preperiodic_rays h.mem h.angle h.one_le h.pre h.lands h.rep hne htwo h.sat one_pos hy hfin hgood,
    allCyclesRepelling_of_preperiodic_rays h.mem h.angle h.one_le h.pre h.lands h.rep hne htwo h.sat one_pos hy hfin⟩

end PreSystem

end

end MLC.Quadratic

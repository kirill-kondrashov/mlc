import Mlc.Research.CornerPieces
import Mlc.Research.DyadicTips
import Mlc.Research.RealFinitelyRenormalizable

/-!
# The theorem of Yoccoz for the puzzle at `α`, without a condition on the critical rings

Consider the puzzle of finitely many periodic rays, at least two, that land at **one** repelling fixed point `α` of `f_c`, `c ∈ M`.

* **`InnerFamily.exists_inner_one`**: if the critical point is in all the domains and no `f^j(0)`, `j ≥ 1`, is in all the pieces `P_n(0)`, then the closure
  of `P_1(f^j(0))` misses the rays for some `j ≥ 1`.
* **`nonempty_parameterRealization_of_rays_at_point`**: so Lemma T holds at `c`, whether the critical point is recurrent or not. If it is recurrent, the piece of
  `exists_inner_one` comes back infinitely often, so infinitely many critical rings are genuine. If it is not, this is Lemma (H) (`CornerPieces.lean`).
* **`nonempty_parameterRealization_of_yoccoz_puzzle`**: `nonempty_parameterRealization_of_yoccoz` without its hypothesis on the critical rings.
* **`nonempty_parameterRealization_of_not_alphaRenormalizable`**: Lemma T holds at every `c ∈ M` that is not `AlphaRenormalizable`, with no other hypothesis.
  The rays at `α` exist because every repelling fixed point is the landing point of a periodic ray, and the ray `0` lands at the other fixed point.
* `not_alphaRenormalizable_neg_two`: the hypothesis holds at `c = -2`.

The proof of `exists_inner_one`. If all the pieces `P_1(f^j(0))` touch the rays, they are corners, and the orbit goes through the corners at `α` as the rays
are permuted; two corners at `α` that meet are equal at all depths. By induction on `n`, `f^j(0)` is in the corner of depth `n` at the ray `σ^j(i₀)`: `f` is
one-to-one on a corner of depth `1` without the critical point, and the critical corner is symmetric. So `f^p(0)` is in all the pieces `P_n(0)`.

That "not `AlphaRenormalizable`" is the same as "not renormalizable" with quadratic-like maps, for parameters with repelling cycles, is classical and is not
proved. Step p = 1 of `docs/plans/preperiodic_rays.md`, section 8.13. The proof has no independent reader.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {W : Set ℂ} {c : ℂ} {ρ : ℝ} {I : Type*} {σ : I → I} {θ : I → ℝ} {A : I → ℂ} {E : I → ℝ → ℂ} {p : ℕ}

/-! ## An inner piece of depth `1` -/

/-- **Corners of depth `0` at one landing point.** If the rays `i`, `j` land together and their corners of depth `0` meet, then `θ i = θ j` modulo `1`. -/
lemma angle_eq_of_corner_zero [Finite I] (h₀ : RaySystem c σ θ E A) (hρ : 0 < ρ) {i j : I} (hij : A i = A j)
    {v : ℂ} (hi : v ∈ corner (sysGraph σ θ) (SysAngle θ) ρ 0 c (θ i))
    (hj : v ∈ corner (sysGraph σ θ) (SysAngle θ) ρ 0 c (θ j)) : ∃ k : ℤ, θ j = θ i + k := by
  by_contra hno
  push Not at hno
  obtain ⟨η, s, h1, h2, h3, h4, h5⟩ := hi
  obtain ⟨η', s', g1, g2, g3, g4, g5⟩ := hj
  -- the ray `j` between two copies of the ray `i`
  obtain ⟨l, hl1, hl2⟩ : ∃ l : ℤ, θ i < θ j + l ∧ θ j + l < θ i + 1 := by
    refine ⟨⌊θ i - θ j⌋ + 1, ?_, ?_⟩
    · push_cast; linarith [Int.lt_floor_add_one (θ i - θ j)]
    · refine lt_of_le_of_ne (by push_cast; linarith [Int.floor_le (θ i - θ j)]) fun e => hno (-⌊θ i - θ j⌋) ?_
      push_cast at e ⊢; linarith
  have q1 : η < θ j + l := by
    by_contra h
    exact h2 (θ j + l) hl1 (not_lt.1 h) (by rw [pow_zero, one_mul]; exact ⟨j, l, rfl⟩)
  have q2 : η' + l < θ i + 1 := by
    by_contra h
    exact g2 (θ i + 1 - l) (by linarith) (by linarith [not_lt.1 h]) (by rw [pow_zero, one_mul]; exact ⟨i, 1 - l, by push_cast; ring⟩)
  refine h₀.not_mem_piece_of_cut hρ hij (φ := η) (φ' := η') (s := s) (s' := s')
    ⟨0, l, l, by simpa using h1, q1, by linarith, by push_cast; linarith⟩ h3 g3 ?_
  show dynRay c η' s' ∈ famPiece (sysGraph σ θ) ρ 0 c (dynRay c η s)
  have e : famPiece (sysGraph σ θ) ρ 0 c (dynRay c η s) = famPiece (sysGraph σ θ) ρ 0 c v := connectedComponentIn_eq h5
  have e' : famPiece (sysGraph σ θ) ρ 0 c (dynRay c η' s') = famPiece (sysGraph σ θ) ρ 0 c v := connectedComponentIn_eq g5
  rw [e, ← e']
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨v, g5⟩)

/-- **Some piece of depth `1` at the critical orbit is inner.** Let finitely many periodic rays of `f_c`, `c ∈ M`, land at **one** point, let the critical
point be in all the domains, and let no `f^j(0)`, `j ≥ 1`, be in all the pieces `P_n(0)`. Then the closure of `P_1(f^j(0))` misses the rays for some
`j ≥ 1`. -/
theorem InnerFamily.exists_inner_one [Finite I] (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (h₀ : RaySystem c σ θ E A)
    (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) (hA : ∀ i j, A i = A j)
    (hρ : 0 < ρ) (hy : ∀ N, (c, (0 : ℂ)) ∈ famDom (sysGraph σ θ) ρ N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ famPiece (sysGraph σ θ) ρ n c 0) :
    ∃ j, 1 ≤ j ∧ closure (famPiece (sysGraph σ θ) ρ 1 c ((fc c)^[j] 0)) ∩ sysGraph σ θ c = ∅ := by
  have G := F.toGraphFamily
  set B := G.base hcW hρ with hB
  set K : ℕ → I → Set ℂ := fun m i => corner (sysGraph σ θ) (SysAngle θ) ρ m c (θ i) with hK
  set z : ℕ → ℂ := fun j => (fc c)^[j] 0 with hz
  have hzs : ∀ j, fc c (z j) = z (j + 1) := fun j => (Function.iterate_succ_apply' _ _ _).symm
  have hzD : ∀ j m, (c, z j) ∈ famDom (sysGraph σ θ) ρ m := fun j m => B.iterate_mem_domain (a := m) (i := j) (hy (m + j))
  have hcD : ∀ m, (c, c) ∈ famDom (sysGraph σ θ) ρ m := fun m => by
    have := hzD 1 m
    rwa [show z 1 = c from fc_zero_eq c] at this
  have hKimg : ∀ m i, fc c '' K (m + 1) i = K m (σ i) := fun m i => by
    obtain ⟨k, hk⟩ := hθ i
    rw [show K m (σ i) = corner (sysGraph σ θ) (SysAngle θ) ρ m c (2 * θ i) from G.corner_congr hcW hk]
    exact G.image_corner hcW hρ (G.corner_nonempty hcW F.finite hc hρ (m + 1) (θ i))
  have hKanti : ∀ m n i, K (m + n) i ⊆ K m i := fun m n i => by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih => exact (G.corner_succ_subset hcW hρ).trans ih
  -- two corners that meet are equal at all depths
  have hKeq : ∀ {m i j v}, v ∈ K m i → v ∈ K m j → ∀ n, K n i = K n j := fun {m i j v} h1 h2 n => by
    obtain ⟨k, hk⟩ := angle_eq_of_corner_zero h₀ hρ (hA i j) (hKanti 0 m i (by rwa [zero_add])) (hKanti 0 m j (by rwa [zero_add]))
    exact (G.corner_congr hcW hk).symm
  by_contra hcon
  push Not at hcon
  -- the pieces of depth `1` are corners
  have htouch : ∀ j, 1 ≤ j → ∃ i, z j ∈ K 1 i := fun j hj => by
    obtain ⟨g, hg, hgΓ⟩ := hcon j hj
    have hgρ : green_function c g ≤ ρ / 2 ^ 1 := by
      refine closure_minimal (t := {w | green_function c w ≤ ρ / 2 ^ 1}) (fun w hw => ?_)
        (isClosed_le (continuous_green_function c) continuous_const) hg
      exact (B.green_lt_of_mem_domain (connectedComponentIn_subset _ _ hw)).le
    have ht : Tendsto (fun w : ℂ => (c, w)) (𝓝 g) (𝓝 (c, g)) := (by fun_prop : Continuous fun w : ℂ => (c, w)).tendsto g
    obtain ⟨w, h1, h2⟩ := (mem_closure_iff_nhds.1 hg) _ (ht.eventually (F.touch_eventually hcW hρ hc hgΓ hgρ))
    obtain ⟨θ₀, ⟨i, k, rfl⟩, h3⟩ := F.exists_corner hcW hc hρ (hzD j 1) (InnerFamily.famTouch_congr h2 (h1 (B.piece_subset_domain 1 _ h2)))
    exact ⟨i, G.corner_add_int hcW k h3⟩
  have hc1 : z 1 = c := fc_zero_eq c
  have hzero : ∀ {m i}, c ∈ K m (σ i) → (0 : ℂ) ∈ K (m + 1) i := fun {m i} h => by
    rw [← hKimg] at h
    obtain ⟨u, hu, hu'⟩ := h
    have hu0 : u = 0 := by
      have : u ^ 2 = 0 := by rw [fc_eq] at hu'; linear_combination hu'
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    exact hu0 ▸ hu
  -- the corner of the critical point
  obtain ⟨i₁, hi₁⟩ := htouch 1 le_rfl
  set i₀ := σ^[p - 1] i₁ with hi₀
  have hσ : σ i₀ = i₁ := by rw [hi₀, ← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]
  have h01 : (0 : ℂ) ∈ K 1 i₀ := hzero (by rw [hσ, ← hc1]; exact hKanti 0 1 i₁ hi₁)
  -- the orbit goes through the corners as `σ` says
  have hfollow : ∀ j, z j ∈ K 1 (σ^[j] i₀) := fun j => by
    induction j with
    | zero => exact h01
    | succ j ih =>
      obtain ⟨i', hi'⟩ := htouch (j + 1) (by omega)
      have h1 := mem_image_of_mem (fc c) ih
      rw [show K 1 (σ^[j] i₀) = K (0 + 1) (σ^[j] i₀) from rfl, hKimg, hzs, ← Function.iterate_succ_apply' σ j i₀] at h1
      rwa [hKeq (hKanti 0 1 i' hi') h1 1] at hi'
  -- so it is in the corners of all depths: a point of the critical corner can be replaced by its negative
  have hall : ∀ n j, z j ∈ K (n + 1) (σ^[j] i₀) := fun n => by
    induction n with
    | zero => exact hfollow
    | succ n ih =>
      intro j
      have h1 := ih (j + 1)
      rw [Function.iterate_succ_apply', ← hKimg, ← hzs] at h1
      obtain ⟨u, hu, hu'⟩ := h1
      by_cases hinj : (0 : ℂ) ∈ K 1 (σ^[j] i₀)
      · have h2 := hKeq hinj h01 (n + 1 + 1)
        have h3 : (0 : ℂ) ∈ K (n + 1 + 1) i₀ := hzero (by rw [← hc1]; exact ih 1)
        have h4 : K (n + 1 + 1) (σ^[j] i₀) = B.piece (n + 1 + 1) 0 := by rw [h2]; exact G.corner_eq hcW h3
        rcases fc_eq_fc_iff.1 hu' with e | e
        · rwa [← e]
        · rw [h4] at hu ⊢
          have hsym : ∀ v ∈ B.piece (n + 1 + 1) 0, -v ∈ B.piece (n + 1 + 1) 0 := fun v hv => by
            have hsub : (fun w : ℂ => -w) '' B.piece (n + 1 + 1) 0 ⊆ B.piece (n + 1 + 1) 0 := by
              refine (isPreconnected_connectedComponentIn.image _ continuous_neg.continuousOn).subset_connectedComponentIn
                ⟨0, B.mem_piece_self (hy _), neg_zero⟩ ?_
              rintro _ ⟨w, hw, rfl⟩
              exact G.neg_mem_domain hcW hρ (B.piece_subset_domain _ _ hw)
            exact hsub ⟨v, hv, rfl⟩
          have := hsym u hu
          rwa [e, neg_neg] at this
      · have h2 := G.injOn_corner hcW hρ (hcD 0) hinj
        rwa [← h2 (by have := hKanti 1 (n + 1) _ (by rwa [add_comm 1]); exact this) (hfollow j) hu']
  -- a contradiction at the time `p`
  obtain ⟨n, hn⟩ := hfin p hp
  have h1 := hall n p
  have h2 : (0 : ℂ) ∈ K (n + 1) i₀ := hall n 0
  rw [hper] at h1
  have h3 : z p ∈ famPiece (sysGraph σ θ) ρ (n + 1) c 0 := by rw [← G.corner_eq hcW h2]; exact h1
  exact hn (B.piece_succ_subset (hy (n + 1)) h3)

/-! ## Lemma T for the puzzle at one landing point -/

/-- **Lemma T for the puzzle of the rays at one fixed point.** Let finitely many periodic rays of `f_c`, `c ∈ M`, at least two, land at one repelling point.
In their puzzle let the critical point be in all the domains, and let no `f^j(0)`, `j ≥ 1`, be in all the pieces `P_n(0)`. Then Lemma T holds at `c`. The
critical point can be recurrent or not. -/
theorem nonempty_parameterRealization_of_rays_at_point [Finite I] [Nonempty I] (hc : c ∈ MandelbrotSet)
    (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c (θ i) (A i)) (hA : ∀ i j, A i = A j)
    (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) (htwo : ∀ i, ∃ j, ∀ k : ℤ, θ j ≠ θ i + k) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem hc hθ hl hp hrep).base hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ ((exists_raySystem hc hθ hl hp hrep).base hρ).piece n 0)
    (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  have h₀ := exists_raySystem hc hθ hl hp hrep
  have htwo' : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k := fun i => (htwo i).imp fun j hj => ⟨hA j i, hj⟩
  set B := (exists_raySystem hc hθ hl hp hrep).base hρ with hB
  by_cases hrec : ∃ N X, ∀ j, X ≤ j → (fc c)^[j] 0 ∉ B.piece N 0
  · obtain ⟨N, X, hX⟩ := hrec
    exact nonempty_parameterRealization_of_periodic_rays_not_recurrent hc hθ hp hper hl hrep htwo' hρ hy hfin hX bud
  push Not at hrec
  refine nonempty_parameterRealization_of_rays hc hθ hp hper hl hrep htwo' hρ hy hfin ((not_criticalTrapped_iff _).2 fun X => ?_) bud
  obtain ⟨W, Y, F, hcW, -⟩ := h₀.exists_innerFamily (l := 0) hc hθ hp hper hl (fun i _ => hrep i)
    (fun i _ => (htwo' i).imp fun j hj => ⟨hper j, hj⟩) (h₀.saturated_of_periodic hp hper) hρ hy
  obtain ⟨j, -, hj⟩ := F.exists_inner_one hcW h₀ hc hθ hp hper hA hρ hy hfin
  obtain ⟨n, hn, hn'⟩ := hrec (1 + j) X
  refine ⟨j + n, by omega, ?_⟩
  have h1 := mem_image_of_mem ((fc c)^[j]) hn'
  rw [B.image_piece_iterate_le (Nat.le_add_left j 1) (hy _), Nat.add_sub_cancel, ← Function.iterate_add_apply] at h1
  rw [B.piece_eq_of_mem h1]
  exact hj

/-! ## Every parameter of `M` -/

/-- The successor on a cycle of `m` indices. -/
def cycSucc (m : ℕ) (i : Fin m) : Fin m := ⟨(i + 1) % m, Nat.mod_lt _ i.pos⟩

/-- The angles `2^i θ`. -/
def cycAngle (θ : ℝ) (m : ℕ) (i : Fin m) : ℝ := 2 ^ (i : ℕ) * θ

lemma cycSucc_iterate {m : ℕ} (i : Fin m) (n : ℕ) : (((cycSucc m)^[n] i : Fin m) : ℕ) = (i + n) % m := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ n ih => rw [Function.iterate_succ_apply']; show (((cycSucc m)^[n] i : Fin m) + 1) % m = _; rw [ih, Nat.mod_add_mod, add_assoc]

lemma cycSucc_period {m : ℕ} (i : Fin m) : (cycSucc m)^[m] i = i := by
  apply Fin.ext; rw [cycSucc_iterate, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

lemma cycAngle_succ {θ : ℝ} {m : ℕ} {j : ℤ} (hj : (2 : ℝ) ^ m * θ = θ + j) (i : Fin m) :
    ∃ k : ℤ, cycAngle θ m (cycSucc m i) = 2 * cycAngle θ m i + k := by
  show ∃ k : ℤ, (2 : ℝ) ^ ((i + 1) % m) * θ = 2 * (2 ^ (i : ℕ) * θ) + k
  rcases Nat.lt_or_ge (i + 1) m with h | h
  · exact ⟨0, by rw [Nat.mod_eq_of_lt h, pow_succ]; push_cast; ring⟩
  · have e : (i : ℕ) + 1 = m := by have := i.2; omega
    refine ⟨-j, ?_⟩
    rw [e, Nat.mod_self, pow_zero, one_mul, ← mul_assoc, ← pow_succ', e, hj]; push_cast; ring

/-- No angle of the cycle is an integer, if `θ` is not. -/
lemma cycAngle_ne_int {θ : ℝ} {m : ℕ} {j : ℤ} (hj : (2 : ℝ) ^ m * θ = θ + j) (h0 : ∀ k : ℤ, θ ≠ k) (i : Fin m) (k : ℤ) : cycAngle θ m i ≠ k := fun hk => by
  have h1 : (2 : ℝ) ^ (i : ℕ) * θ = k := hk
  have h2 : (2 : ℝ) ^ m = 2 ^ (m - i : ℕ) * 2 ^ (i : ℕ) := by rw [← pow_add, Nat.sub_add_cancel i.2.le]
  refine h0 (2 ^ (m - i : ℕ) * k - j) ?_
  rw [h2, mul_assoc, h1] at hj
  push_cast; linarith

/-- Two angles of the cycle are different modulo `1`, if `θ` is not an integer. -/
lemma cycAngle_two {θ : ℝ} {m : ℕ} {j : ℤ} (hj : (2 : ℝ) ^ m * θ = θ + j) (h0 : ∀ k : ℤ, θ ≠ k) (i : Fin m) :
    ∃ i', ∀ k : ℤ, cycAngle θ m i' ≠ cycAngle θ m i + k := by
  refine ⟨cycSucc m i, fun k hk => ?_⟩
  obtain ⟨k', hk'⟩ := cycAngle_succ hj i
  exact cycAngle_ne_int hj h0 i (k - k') (by push_cast; linarith)

/-- The landing points of the cycle, if the ray `θ` lands at a fixed point. -/
lemma cycAngle_lands (hc : c ∈ MandelbrotSet) {θ : ℝ} {α : ℂ} (hl : Lands c θ α) (hα : fc c α = α) (m : ℕ) (i : Fin m) : Lands c (cycAngle θ m i) α := by
  have := hl.iterate hc i
  rwa [Function.iterate_fixed hα] at this

lemma norm_deriv_iterate_fixed {α : ℂ} (hα : fc c α = α) (n : ℕ) : ‖deriv ((fc c)^[n]) α‖ = ‖2 * α‖ ^ n := by
  have h1 : HasDerivAt (fc c) (2 * α) α := by
    have : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * α) α := by simpa using (hasDerivAt_pow 2 α).add_const c
    exact this
  rw [(h1.iterate α hα n).deriv, norm_pow]

/-- The graph of a ray datum is the graph of the system of its rays. -/
lemma rayData_graph_eq_sysGraph (d : RayData c (psiU c)) {q : ℚ} (hΘ : d.Θ = cycleAngles q p) (hp : 1 ≤ p)
    (h : RaySystem c (cycSucc p) (cycAngle (q : ℝ) p) (fun i s => dynRay c (cycAngle (q : ℝ) p i) s) fun _ => d.α) :
    d.Γ = sysGraph (cycSucc p) (cycAngle (q : ℝ) p) c := by
  have hfr : ∀ k : ℕ, ((Int.fract ((2 : ℚ) ^ k * q) : ℚ) : ℝ) = 2 ^ k * (q : ℝ) + ((-⌊(2 : ℚ) ^ k * q⌋ : ℤ) : ℝ) := fun k => by
    rw [Int.fract]; push_cast; ring
  rw [h.graph_eq]
  ext z
  constructor
  · intro hz
    rcases d.mem_Γ_cases hz with rfl | ⟨θ, hθ, s, hs, rfl⟩
    · exact ⟨⟨0, hp⟩, Or.inl rfl⟩
    · obtain ⟨k, hk, rfl⟩ := mem_cycleAngles.1 (hΘ ▸ hθ)
      refine ⟨⟨k, hk⟩, Or.inr ⟨Real.exp s, Real.one_lt_exp_iff.2 hs, ?_⟩⟩
      rw [extRay_eq_dynRay, hfr, dynRay_add_int c _ _ (Real.exp_pos s)]; rfl
  · rintro ⟨i, rfl | ⟨s, hs, rfl⟩⟩
    · exact d.α_mem_Γ
    · have h1 := d.extRay_mem_Γ (hΘ ▸ mem_cycleAngles.2 ⟨i, i.2, rfl⟩ : Int.fract ((2 : ℚ) ^ (i : ℕ) * q) ∈ d.Θ) (Real.log_pos hs)
      rwa [extRay_eq_dynRay, Real.exp_log (by linarith), hfr, dynRay_add_int c _ _ (by linarith)] at h1

/-- **The theorem of Yoccoz in the parameter plane without the condition on the critical rings.** Let the rays of the cycle of `q`, at least two, land at the
repelling fixed point `α` of `f_c`, `c ∈ M`. In the puzzle of these rays let the critical point be in all the domains, and let no `f^j(0)`, `j ≥ 1`, be in all
the pieces `P_n(0)`. Then Lemma T holds at `c`. This is `nonempty_parameterRealization_of_yoccoz` without its last hypothesis. -/
theorem nonempty_parameterRealization_of_yoccoz_puzzle (hc : c ∈ MandelbrotSet) (d : RayData c (psiU c)) {q : ℚ} {m : ℤ} (hp : 1 ≤ p)
    (hm : (2 : ℚ) ^ p * q = q + m) (hΘ : d.Θ = cycleAngles q p) (h2 : 1 < d.Θ.card) (hrep : 1 < ‖2 * d.α‖) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase (isInvBottcher_psiU hc) hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase (isInvBottcher_psiU hc) hρ).piece n 0) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  have hm' : (2 : ℝ) ^ p * (q : ℝ) = q + m := by exact_mod_cast hm
  have h0 : ∀ k : ℤ, (q : ℝ) ≠ k := fun k hk => by
    have hk' : q = k := by exact_mod_cast hk
    have hsub : cycleAngles q p ⊆ {0} := fun θ hθ => by
      obtain ⟨n, -, rfl⟩ := mem_cycleAngles.1 hθ
      rw [Finset.mem_singleton, hk', show (2 : ℚ) ^ n * (k : ℚ) = ((2 ^ n * k : ℤ) : ℚ) by push_cast; ring, Int.fract_intCast]
    have := Finset.card_le_card hsub
    rw [← hΘ, Finset.card_singleton] at this
    omega
  have hlq : Lands c (q : ℝ) d.α := by
    have h1 := tendsto_dynRay_of_extRay (d.land (Int.fract ((2 : ℚ) ^ 0 * q)) (hΘ ▸ mem_cycleAngles.2 ⟨0, hp, rfl⟩))
    have h3 := Lands.add_int h1 ⌊q⌋
    have e : ((Int.fract ((2 : ℚ) ^ 0 * q) : ℚ) : ℝ) + (⌊q⌋ : ℝ) = q := by
      rw [pow_zero, one_mul, Int.fract]; push_cast; ring
    rwa [e] at h3
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hl : ∀ i, Lands c (cycAngle (q : ℝ) p i) ((fun _ : Fin p => d.α) i) := cycAngle_lands hc hlq d.fixed p
  have hrep' : ∀ i, 1 < ‖deriv ((fc c)^[p]) ((fun _ : Fin p => d.α) i)‖ := fun _ => by
    show 1 < ‖deriv ((fc c)^[p]) d.α‖
    rw [norm_deriv_iterate_fixed d.fixed]; exact one_lt_pow₀ hrep (by omega)
  have h₀ := exists_raySystem hc (cycAngle_succ hm') hl hp hrep'
  have hB : d.toBase (isInvBottcher_psiU hc) hρ = h₀.base hρ := puzzleBase_ext (rayData_graph_eq_sysGraph d hΘ hp h₀) rfl
  rw [hB] at hy hfin
  exact nonempty_parameterRealization_of_rays_at_point hc (cycAngle_succ hm') hp cycSucc_period hl (fun _ _ => rfl) hrep' (cycAngle_two hm' h0) hρ hy hfin bud

/-- **The puzzle at `α` is renormalizable**: for the rays of a cycle of at least two angles at a repelling fixed point `α` of `f_c`, some `f^n(0)`, `n ≥ 1`, is
in all the pieces `P_N(0)`. Classically this says that `f_c` is renormalizable (this translation is not proved here). -/
def AlphaRenormalizable (c : ℂ) : Prop :=
  ∃ (θ : ℝ) (m : ℕ) (j : ℤ) (α : ℂ) (ρ : ℝ) (n : ℕ), 1 ≤ m ∧ (2 : ℝ) ^ m * θ = θ + j ∧ (∀ k : ℤ, θ ≠ k) ∧ fc c α = α ∧ 1 < ‖2 * α‖ ∧ Lands c θ α ∧ 0 < ρ ∧
    1 ≤ n ∧ ∀ N, (fc c)^[n] 0 ∈ famPiece (sysGraph (cycSucc m) (cycAngle θ m)) ρ N c 0

/-- **Lemma T at every `c ∈ M` whose puzzle at `α` is not renormalizable**, with no other hypothesis: the theorem of Yoccoz in the parameter plane, for the
puzzle at `α`. That the rays at `α` exist is a part of the statement. -/
theorem nonempty_parameterRealization_of_not_alphaRenormalizable (hc : c ∈ MandelbrotSet) (h : ¬ AlphaRenormalizable c) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  -- a fixed point that is not repelling
  have hfixed : ∀ z, fc c z = z → 1 < ‖2 * z‖ ∨ Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := fun z hz => by
    have hz' : (fc c)^[1] z = z := hz
    have hd := norm_deriv_iterate_fixed hz 1
    rw [pow_one] at hd
    rcases lt_trichotomy ‖2 * z‖ 1 with h1 | h1 | h1
    · exact Or.inr (MLC.Research.nonempty_parameterRealization_of_interior (mem_interior_of_attracting le_rfl hz' (by rwa [hd])) bud)
    · exact Or.inr (nonempty_parameterRealization_of_indifferent_cycle le_rfl hz' (by rwa [hd]) bud)
    · exact Or.inl h1
  by_cases hq : c = 1 / 4
  · refine (hfixed (1 / 2) (by rw [fc_eq, hq]; norm_num)).resolve_left (by norm_num)
  -- the ray `0` lands at `β`, and `α` is the other fixed point
  obtain ⟨β, hβ, hβr⟩ := exists_beta hc hq
  have hβf : fc c β = β := by
    have := hβ.iterate hc 1
    rw [mul_zero] at this
    exact tendsto_nhds_unique this hβ
  set α := 1 - β with hα
  have hαf : fc c α = α := by rw [fc_eq] at hβf ⊢; rw [hα]; linear_combination hβf
  rcases hfixed α hαf with hαr | h'
  swap
  · exact h'
  obtain ⟨θ, m, hm, ⟨j, hj⟩, hθ⟩ := exists_ray_lands_of_repelling (q := 1) hc hαf (by rw [norm_deriv_iterate_fixed hαf, pow_one]; exact hαr)
  have h0 : ∀ k : ℤ, θ ≠ k := fun k hk => by
    have h1 : Lands c θ β := by have := hβ.add_int k; rwa [zero_add, ← hk] at this
    have h2 : α = β := tendsto_nhds_unique hθ h1
    have h3 : 2 * α = 1 := by rw [hα] at h2 ⊢; linear_combination h2
    rw [h3, norm_one] at hαr
    exact lt_irrefl _ hαr
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hl : ∀ i, Lands c (cycAngle θ m i) ((fun _ : Fin m => α) i) := cycAngle_lands hc hθ hαf m
  have hrep : ∀ i, 1 < ‖deriv ((fc c)^[m]) ((fun _ : Fin m => α) i)‖ := fun _ => by
    show 1 < ‖deriv ((fc c)^[m]) α‖
    rw [norm_deriv_iterate_fixed hαf]; exact one_lt_pow₀ hαr (by omega)
  have h₀ := exists_raySystem hc (cycAngle_succ hj) hl hm hrep
  -- the critical orbit falls on `α`, or the critical point is in all the domains
  by_cases hfall : ∃ n, (fc c)^[n] c = α
  · obtain ⟨n, hn⟩ := hfall
    exact nonempty_parameterRealization_of_falls_repelling (q := 1) hαf (by rw [norm_deriv_iterate_fixed hαf, pow_one]; exact hαr) hn bud
  push Not at hfall
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  have hy : ∀ N, (0 : ℂ) ∈ (h₀.base one_pos).domain N := fun N => by
    refine (h₀.base one_pos).mem_domain_of_mem_K (zero_mem_K hc) fun hN => ?_
    have hN : (fc c)^[N] 0 ∈ sysGraph (cycSucc m) (cycAngle θ m) c := hN
    have hα0 : (fc c)^[N] 0 = α := by
      rw [h₀.graph_eq] at hN
      obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hN
      · exact e
      · have h1 := PuzzleBase.green_iterate (c := c) N 0
        rw [e, h₀.green i hs, hG0, mul_zero] at h1
        exact absurd h1 (Real.log_pos hs).ne'
    refine hfall N ?_
    have h1 : (fc c)^[N] (fc c 0) = α := by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hα0, hαf]
    rwa [fc_zero_eq] at h1
  refine nonempty_parameterRealization_of_rays_at_point hc (cycAngle_succ hj) hm cycSucc_period hl (fun _ _ => rfl) hrep (cycAngle_two hj h0) one_pos hy
    (fun n hn => ?_) bud
  by_contra hcon
  push Not at hcon
  exact h ⟨θ, m, j, α, 1, n, hm, hj, h0, hαf, hαr, hθ, one_pos, hn, hcon⟩

/-! ## The hypothesis is not empty -/

/-- **The critical value is not in the piece of the critical point**, already at the depth `0`, for the rays at one point with angles that are no integers. -/
theorem InnerFamily.value_not_mem_piece_zero [Finite I] (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (h₀ : RaySystem c σ θ E A)
    (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) (hA : ∀ i j, A i = A j) [Nonempty I]
    (hint : ∀ i, ∀ k : ℤ, θ i ≠ k) (hρ : 0 < ρ) (hy : (c, (0 : ℂ)) ∈ famDom (sysGraph σ θ) ρ 0) : c ∉ famPiece (sysGraph σ θ) ρ 0 c 0 := by
  intro hmem
  have G := F.toGraphFamily
  -- the piece of the critical point is a corner
  obtain ⟨φ, s, hs, hsρ, hφ, h1⟩ := G.exists_ray_mem_piece hcW hc hρ hy
  rw [pow_zero, one_mul] at hφ
  obtain ⟨θ₀, η, ⟨i, k, rfl⟩, h2, h3, h4, -⟩ := exists_near_angle_of_finite F.finite F.finite (fun _ h k => h.add_int k)
    ⟨_, ⟨Classical.arbitrary I, 0, rfl⟩⟩ hφ 0
  have e : famPiece (sysGraph σ θ) ρ 0 c 0 = famPiece (sysGraph σ θ) ρ 0 c (dynRay c φ s) := connectedComponentIn_eq h1
  have h5 : ∀ v ∈ famPiece (sysGraph σ θ) ρ 0 c 0, v ∈ corner (sysGraph σ θ) (SysAngle θ) ρ 0 c (θ i) := fun v hv =>
    G.corner_add_int hcW k ⟨φ, s, h2.trans_le h3, fun u h6 h7 => by rw [pow_zero, one_mul]; exact h4 u h6 h7, hs, hsρ, by rw [← e]; exact hv⟩
  -- so it is the image of a corner of depth `1`, which contains the critical point
  set i' := σ^[p - 1] i with hi'
  have hσ : σ i' = i := by rw [hi', ← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]
  obtain ⟨k₁, hk₁⟩ := hθ i'
  have h6 : c ∈ corner (sysGraph σ θ) (SysAngle θ) ρ 0 c (2 * θ i') := by
    rw [← G.corner_congr hcW hk₁, hσ]; exact h5 c hmem
  rw [← G.image_corner hcW hρ (G.corner_nonempty hcW F.finite hc hρ (0 + 1) (θ i'))] at h6
  obtain ⟨u, hu, hu'⟩ := h6
  have hu0 : u = 0 := by
    have : u ^ 2 = 0 := by rw [fc_eq] at hu'; linear_combination hu'
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  rw [hu0] at hu
  obtain ⟨k₂, hk₂⟩ := angle_eq_of_corner_zero h₀ hρ (hA i i') (h5 0 (mem_connectedComponentIn hy)) (G.corner_succ_subset hcW hρ hu)
  rw [hσ] at hk₁
  exact hint i' (-k₁ - k₂) (by push_cast; linarith)

/-- **The hypothesis `¬ AlphaRenormalizable c` holds at `c = -2`**, so the last theorem is not empty. -/
theorem not_alphaRenormalizable_neg_two : ¬ AlphaRenormalizable (-2) := by
  rintro ⟨θ, m, j, α, ρ, n, hm, hj, h0, hα, hαr, hl, hρ, hn, hall⟩
  have hc : (-2 : ℂ) ∈ MandelbrotSet := yoccozParam_neg_two.choose
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hl' : ∀ i, Lands (-2) (cycAngle θ m i) ((fun _ : Fin m => α) i) := cycAngle_lands hc hl hα m
  have hrep : ∀ i, 1 < ‖deriv ((fc (-2))^[m]) ((fun _ : Fin m => α) i)‖ := fun _ => by
    show 1 < ‖deriv ((fc (-2))^[m]) α‖
    rw [norm_deriv_iterate_fixed hα]; exact one_lt_pow₀ hαr (by omega)
  have h₀ := exists_raySystem hc (cycAngle_succ hj) hl' hm hrep
  set B := h₀.base hρ with hB
  have hy : ∀ N, (0 : ℂ) ∈ B.domain N := fun N => connectedComponentIn_nonempty_iff.1 ⟨_, hall N⟩
  obtain ⟨W, Y, F, hcW, -⟩ := h₀.exists_innerFamily (l := 0) hc (cycAngle_succ hj) hm cycSucc_period hl' (fun i _ => hrep i)
    (fun i _ => (cycAngle_two hj h0 i).imp fun j hj => ⟨cycSucc_period j, rfl, hj⟩) (h₀.saturated_of_periodic hm cycSucc_period) hρ hy
  have hval := F.value_not_mem_piece_zero hcW h₀ hc (cycAngle_succ hj) hm cycSucc_period (fun _ _ => rfl)
    (cycAngle_ne_int hj h0) hρ (hy 0)
  have hf0 : fc (-2) 0 = -2 := fc_zero_eq _
  have hf1 : fc (-2) (-2) = 2 := by rw [fc_eq]; norm_num
  have hf2 : fc (-2) 2 = 2 := by rw [fc_eq]; norm_num
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hval (by have := hall 0; rwa [zero_add, Function.iterate_one, hf0] at this)
  · -- `f^n(0) = 2` is fixed, so the critical value is in the piece of `2`, which is that of `0`
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h2 : (fc (-2))^[k + 1 + 1] 0 = 2 := by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hf0, hf1, Function.iterate_fixed hf2]
    have h3 : (2 : ℂ) ∈ B.piece 0 0 := by have := hall 0; rwa [h2] at this
    have h4 : (2 : ℂ) ∈ B.piece (0 + 1) 0 := by have := hall 1; rwa [h2] at this
    have h5 := mem_image_of_mem (fc (-2)) h4
    rw [B.image_piece_succ (hy (0 + 1)), hf0, hf2] at h5
    have h6 : (-2 : ℂ) ∈ B.domain 0 := connectedComponentIn_nonempty_iff.1 ⟨_, h5⟩
    refine hval ?_
    show (-2 : ℂ) ∈ B.piece 0 0
    rw [← B.piece_eq_of_mem h3, B.piece_eq_of_mem h5]
    exact B.mem_piece_self h6

end

end MLC.Quadratic

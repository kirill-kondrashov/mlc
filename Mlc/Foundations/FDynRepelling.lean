import Mlc.Foundations.FDynTractCount
import Mlc.Foundations.FDynRayLanding
import Mlc.Foundations.FDynRayExtension
import Mlc.Foundations.FDynLocalInverse
import Mlc.Foundations.FDynPuzzle

/-!
# An access to a repelling periodic point

Let `c ∈ M` and let `z` be a repelling fixed point of `h = f_c^q`. There is an inverse branch `g` of `h` on a disc `D` about `z`, which contracts to `z`
(`exists_repelling_branch`); `z` is in the closure of `ℂ ∖ K_c` (`mem_closure_compl_K_of_repelling`). By the recurrence of the components of
`D ∖ K_c` (`exists_same_component`) **a point `w ∈ D ∖ K_c` and its image `g^m(w)`, `m ≥ 1`, are joined by a path in `D ∖ K_c`** (`exists_recurrent_path`).
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c z : ℂ} {q : ℕ}

/-- `g` is an inverse branch of `h` on `B(z, R)`, contracting to the fixed point `z`. -/
structure RepBranch (h g : ℂ → ℂ) (z : ℂ) (R κ : ℝ) : Prop where
  hR : 0 < R
  hκ0 : 0 ≤ κ
  hκ : κ < 1
  maps : ∀ x ∈ ball z R, g x ∈ ball z R
  right : ∀ x ∈ ball z R, h (g x) = x
  inj : InjOn h (ball z R)
  contr : ∀ x ∈ ball z R, ∀ y ∈ ball z R, ‖g x - g y‖ ≤ κ * ‖x - y‖
  fix : g z = z

namespace RepBranch

variable {h g : ℂ → ℂ} {R κ : ℝ}

lemma left (B : RepBranch h g z R κ) {x : ℂ} (hx : x ∈ ball z R) (hhx : h x ∈ ball z R) : g (h x) = x :=
  B.inj (B.maps _ hhx) hx (B.right _ hhx)

lemma maps_iter (B : RepBranch h g z R κ) {x : ℂ} (hx : x ∈ ball z R) (n : ℕ) : g^[n] x ∈ ball z R := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact B.maps _ ih

lemma right_iter (B : RepBranch h g z R κ) {x : ℂ} (hx : x ∈ ball z R) (n : ℕ) : h^[n] (g^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply' g, Function.iterate_succ_apply h, B.right _ (B.maps_iter hx n), ih]

lemma left_iter (B : RepBranch h g z R κ) {x : ℂ} (n : ℕ) (hx : ∀ i ≤ n, h^[i] x ∈ ball z R) : g^[n] (h^[n] x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply g, Function.iterate_succ_apply' h,
      B.left (hx n (by omega)) (by rw [← Function.iterate_succ_apply' h]; exact hx _ le_rfl)]
    exact ih fun i hi => hx i (by omega)

lemma norm_iter_le (B : RepBranch h g z R κ) {x : ℂ} (hx : x ∈ ball z R) (n : ℕ) : ‖g^[n] x - z‖ ≤ κ ^ n * R := by
  induction n with
  | zero => simpa [dist_eq_norm] using (mem_ball.1 hx).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    have := B.contr _ (B.maps_iter hx n) z (mem_ball_self B.hR)
    rw [B.fix] at this
    calc _ ≤ κ * ‖g^[n] x - z‖ := this
      _ ≤ κ * (κ ^ n * R) := mul_le_mul_of_nonneg_left ih B.hκ0
      _ = _ := by ring

lemma tendsto_iter (B : RepBranch h g z R κ) {x : ℂ} (hx : x ∈ ball z R) : Tendsto (fun n => g^[n] x) atTop (𝓝 z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (B.norm_iter_le hx) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one B.hκ0 B.hκ).mul_const R

lemma continuousOn (B : RepBranch h g z R κ) : ContinuousOn g (ball z R) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨κ, B.hκ0⟩) fun x hx y hy => ?_).continuousOn
  rw [dist_eq_norm, dist_eq_norm]; exact B.contr x hx y hy

lemma continuousOn_iter (B : RepBranch h g z R κ) (n : ℕ) : ContinuousOn g^[n] (ball z R) := by
  induction n with
  | zero => exact continuousOn_id
  | succ n ih => rw [Function.iterate_succ']; exact B.continuousOn.comp ih fun x hx => B.maps_iter hx n

end RepBranch

/-- A repelling fixed point of `f_c^q` has a contracting inverse branch. -/
theorem exists_repelling_branch (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) :
    ∃ g R κ, RepBranch ((fc c)^[q]) g z R κ := by
  obtain ⟨μ, hμ, ρ, hρ, δ, hδ, hexp⟩ := iterate_expansion hrep
  have hexp := hexp c (by simpa using hδ)
  have hμ0 : 0 < μ := by linarith
  have hcont : Continuous ((fc c)^[q]) := (continuous_fc c).iterate q
  have hop : IsOpenMap ((fc c)^[q]) := isOpenMap_iterate_fc c q
  have himg := ball_subset_image_of_expanding hop hcont hρ hμ0 fun x hx => hexp x z hx (by simpa using hρ.le)
  rw [hz] at himg
  have hex : ∀ x ∈ ball z ρ, ∃ y ∈ ball z ρ, (fc c)^[q] y = x := fun x hx =>
    himg (ball_subset_ball (by nlinarith) hx)
  choose! g hg1 hg2 using hex
  have hle : ∀ x ∈ ball z ρ, ‖x - z‖ ≤ ρ := fun x hx => by rw [← dist_eq_norm]; exact (mem_ball.1 hx).le
  have hinj : InjOn ((fc c)^[q]) (ball z ρ) := fun x hx y hy h => by
    have := hexp x y (hle x hx) (hle y hy)
    rw [h, sub_self, norm_zero] at this
    have h2 : ‖x - y‖ ≤ 0 := by by_contra h3; push Not at h3; nlinarith
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hzb := mem_ball_self (x := z) hρ
  refine ⟨g, ρ, μ⁻¹, hρ, by positivity, inv_lt_one_of_one_lt₀ hμ, hg1, hg2, hinj, fun x hx y hy => ?_,
    hinj (hg1 z hzb) hzb (by rw [hg2 z hzb, hz])⟩
  have := hexp (g x) (g y) (hle _ (hg1 x hx)) (hle _ (hg1 y hy))
  rw [hg2 x hx, hg2 y hy] at this
  rw [inv_mul_eq_div, le_div_iff₀ hμ0]; linarith

/-- A repelling periodic point is in the closure of the basin of infinity. -/
theorem mem_closure_compl_K_of_repelling (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) : z ∈ closure (K c)ᶜ := by
  by_contra hcon
  rw [closure_compl, notMem_compl_iff, mem_interior_iff_mem_nhds] at hcon
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hcon
  obtain ⟨B, hB⟩ := (filled_julia_set_compact c).isBounded.exists_norm_le
  have hd : Differentiable ℂ ((fc c)^[q]) := differentiable_iterate_fc c q
  have hbd : ∀ n : ℕ, ‖deriv ((fc c)^[q]) z‖ ^ n ≤ B / r := by
    intro n
    have h1 : HasDerivAt (((fc c)^[q])^[n]) (deriv ((fc c)^[q]) z ^ n) z := HasDerivAt.iterate z (hd z).hasDerivAt hz n
    have hKn : ∀ (k : ℕ) (x : ℂ), x ∈ K c → (fc c)^[k] x ∈ K c := by
      intro k x hx
      induction k with
      | zero => exact hx
      | succ k ih => rw [Function.iterate_succ_apply']; exact fc_mem_K_iff.2 ih
    have h2 := norm_deriv_le_of_forall_mem_sphere_norm_le (f := ((fc c)^[q])^[n]) (C := B) hr (hd.iterate n).diffContOnCl fun x hx => by
      rw [← Function.iterate_mul]; exact hB _ (hKn _ x (hrK (sphere_subset_closedBall hx)))
    rwa [h1.deriv, norm_pow] at h2
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt hrep).eventually_gt_atTop (B / r) |>.exists
  exact absurd (hbd n) (not_le.2 hn)

/-- **The recurrent path.** For a repelling fixed point `z` of `f_c^q` there are a contracting inverse branch `g` on a disc `D`, `m ≥ 1` and
a path in `D ∖ K_c` from a point `w` to `g^m(w)`. -/
theorem exists_recurrent_path (hc : c ∈ MandelbrotSet) (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) :
    ∃ g R κ, RepBranch ((fc c)^[q]) g z R κ ∧ ∃ (m : ℕ) (w : ℂ) (γ : Path w (g^[m] w)), 1 ≤ m ∧ ∀ t, γ t ∈ ball z R ∩ (K c)ᶜ := by
  obtain ⟨g, R, κ, B⟩ := exists_repelling_branch hz hrep
  refine ⟨g, R, κ, B, ?_⟩
  have hU : IsOpen (K c)ᶜ := (filled_julia_set_compact c).isClosed.isOpen_compl
  have hV : IsOpen (ball z R ∩ (K c)ᶜ) := isOpen_ball.inter hU
  obtain ⟨w₀, hw1, hw2⟩ := mem_closure_iff.1 (mem_closure_compl_K_of_repelling hz hrep) _ isOpen_ball (mem_ball_self B.hR)
  have hgood := goodLog_choice c
  have hUc : Uc c = (K c)ᶜ := Uc_eq_compl_K hc
  have hgr : ∀ n, green_function c (g^[n] w₀) = ((2 : ℝ) ^ q)⁻¹ ^ n * green_function c w₀ := by
    intro n
    have := green_iterate c (q * n) (g^[n] w₀)
    rw [Function.iterate_mul, B.right_iter hw1 n] at this
    rw [this, pow_mul, inv_pow, inv_mul_cancel_left₀ (by positivity)]
  have hpos : 0 < green_function c w₀ := (green_function_pos_iff_not_mem_K c w₀).2 hw2
  have hmem : ∀ n, g^[n] w₀ ∈ ball z R ∩ (K c)ᶜ := fun n =>
    ⟨B.maps_iter hw1 n, (green_function_pos_iff_not_mem_K c _).1 (by rw [hgr]; positivity)⟩
  obtain ⟨i, j, hij, hcomp⟩ := exists_same_component (Φ := bottcherU c (LogChoice c)) (G := green_function c) (U := (K c)ᶜ)
    (w := fun n => g^[n] w₀) (lam := ((2 : ℝ) ^ q)⁻¹) B.hR hU (continuous_green_function c) (green_function_nonneg c)
    (fun y hy => (green_function_eq_zero_iff_mem_K c y).2 (not_not.1 hy))
    (by rw [← hUc]; exact bottcherU_differentiableOn hgood.1.eq_log hgood.1.diff)
    (fun y hy => norm_bottcherU hgood.1 (by rw [hUc]; exact hy)) B.hκ B.hκ0 (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) hmem (B.norm_iter_le hw1) hgr hpos
  have hpc : IsPathConnected (connectedComponentIn (ball z R ∩ (K c)ᶜ) (g^[i] w₀)) :=
    hV.connectedComponentIn.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 (hmem i))
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (mem_connectedComponentIn (hmem i)) _ hcomp
  have e : g^[j] w₀ = g^[j - i] (g^[i] w₀) := by rw [← Function.iterate_add_apply]; congr 2; omega
  exact ⟨j - i, g^[i] w₀, γ.cast rfl e.symm, by omega, fun t => connectedComponentIn_subset _ _ (hγ t)⟩

end

end MLC.Quadratic

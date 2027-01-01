import MlcUnconditional.AlphaCycle
import MlcUnconditional.Renormalization
import MlcUnconditional.ReturnCount
import Mlc.Research.AlphaPuzzle

/-!
# A graph of rays that the critical pieces do not touch

Let `f_c` have small sets `J` of period `P` that are disjoint (a primitive renormalization), and let a periodic ray `θ` land at a point `z` with `f_c^n(z) = z`, where `n < P` divides `P`, and
`2^n θ ≠ θ` modulo 1. Take the graph of the rays `2^i θ`.

* `SmallSet.subset_domain`, `SmallSet.mem_piece`: the small sets are not cut by the preimages of the graph.
* **`not_touch`**: for some depth `M` the closure of the critical piece `P_M(0)` does not meet the graph below its potential. If it does at all depths, a point `a` of the cycle is in the closures of all
  critical pieces. The return time of these pieces is not a divisor of `n`, because the ray would be fixed by `2^n`; so it is `P`, `a` is in the small set `J`, and `f_c^n(a) = a` is in two of them.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Necklace

open Quadratic Dictionary MLC.Bridge

noncomputable section

/-- **Disjoint small sets of period `P`.** -/
structure SmallSet (c : ℂ) (P : ℕ) (J : Set ℂ) : Prop where
  pos : 0 < P
  conn : IsPreconnected J
  zero : (0 : ℂ) ∈ J
  sub : J ⊆ Quadratic.K c
  maps : MapsTo (fc c)^[P] J J
  disj : ∀ a < P, ∀ b < P, a ≠ b → Disjoint ((fc c)^[a] '' J) ((fc c)^[b] '' J)

namespace SmallSet

variable {c : ℂ} {P : ℕ} {J : Set ℂ} (S : SmallSet c P J)
include S

lemma maps_mod (N : ℕ) {w : ℂ} (hw : w ∈ J) : (fc c)^[N] w ∈ (fc c)^[N % P] '' J := by
  have h1 : ∀ k, (fc c)^[P * k] w ∈ J := fun k => by rw [Function.iterate_mul]; exact S.maps.iterate k hw
  refine ⟨(fc c)^[P * (N / P)] w, h1 _, ?_⟩
  rw [← Function.iterate_add_apply, Nat.mod_add_div]

/-- A point on the orbit of the small set is not periodic with a period that is not a multiple of `P`. -/
lemma not_periodic {k : ℕ} (hk : ¬ P ∣ k) {N : ℕ} {w : ℂ} (hw : w ∈ J) : (fc c)^[k] ((fc c)^[N] w) ≠ (fc c)^[N] w := fun h => by
  have h1 := S.maps_mod N hw
  have h2 := S.maps_mod (k + N) hw
  rw [Function.iterate_add_apply, h] at h2
  have hne : N % P ≠ (k + N) % P := fun e => hk (by
    have h3 : N ≡ k + N [MOD P] := e
    have h4 : 0 + N ≡ k + N [MOD P] := by rwa [zero_add]
    exact (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' N h4).symm))
  exact disjoint_left.1 (S.disj _ (Nat.mod_lt _ S.pos) _ (Nat.mod_lt _ S.pos) hne) h1 h2

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {A : I → ℂ} {E : I → ℝ → ℂ} {ρ : ℝ}

/-- **The small set is not cut** by the preimages of the graph, if the landing points have a period that is not a multiple of `P`. -/
theorem subset_domain (h : RaySystem c σ θ E A) (hρ : 0 < ρ) {k : ℕ} (hk : ¬ P ∣ k) (hA : ∀ i, (fc c)^[k] (A i) = A i) (N : ℕ) : J ⊆ {w | (c, w) ∈ famDom (sysGraph σ θ) ρ N} := by
  intro w hw
  have hG : green_function c w = 0 := (green_function_eq_zero_iff_mem_K c w).2 (S.sub hw)
  have hGN : green_function c ((fc c)^[N] w) = 0 := by rw [PuzzleBase.green_iterate, hG, mul_zero]
  refine ⟨by show green_function c ((fc c)^[N] w) < ρ; rw [hGN]; exact hρ, fun hmem => ?_⟩
  have hmem : (fc c)^[N] w ∈ sysGraph σ θ c := hmem
  rw [h.graph_eq] at hmem
  obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hmem
  · exact S.not_periodic hk (N := N) hw (by rw [e]; exact hA i)
  · rw [e, h.green i hs] at hGN; exact (Real.log_pos hs).ne' hGN

theorem subset_piece (h : RaySystem c σ θ E A) (hρ : 0 < ρ) {k : ℕ} (hk : ¬ P ∣ k) (hA : ∀ i, (fc c)^[k] (A i) = A i) (N : ℕ) : J ⊆ famPiece (sysGraph σ θ) ρ N c 0 :=
  S.conn.subset_connectedComponentIn S.zero (S.subset_domain h hρ hk hA N)

lemma iterate_mem (j : ℕ) : (fc c)^[P * j] 0 ∈ J := by rw [Function.iterate_mul]; exact S.maps.iterate j S.zero

end SmallSet

/-! ## The returns -/

section returns
variable {c : ℂ} (B : PuzzleBase c)

/-- Two returns give a third one. -/
lemma ret_add {q r : ℕ} (hq : ∀ N, (fc c)^[q] 0 ∈ B.piece N 0) (hr : ∀ N, (fc c)^[r] 0 ∈ B.piece N 0) (N : ℕ) : (fc c)^[q + r] 0 ∈ B.piece N 0 := by
  have h1 := B.mem_piece_iterate (t := r) (hq (N + r))
  rw [← Function.iterate_add_apply, add_comm r] at h1
  exact B.mem_piece_trans (hr N) h1

lemma ret_mul (h0 : ∀ n, (0 : ℂ) ∈ B.domain n) {q : ℕ} (hq : ∀ N, (fc c)^[q] 0 ∈ B.piece N 0) (k N : ℕ) : (fc c)^[q * k] 0 ∈ B.piece N 0 := by
  induction k generalizing N with
  | zero => simpa using B.mem_piece_self (h0 N)
  | succ k ih => rw [Nat.mul_succ]; exact ret_add B ih hq N

/-- The first return divides every return. -/
lemma ret_dvd (h0 : ∀ n, (0 : ℂ) ∈ B.domain n) {q r : ℕ} (hq1 : 1 ≤ q) (hq : ∀ N, (fc c)^[q] 0 ∈ B.piece N 0) (hmin : ∀ j, 1 ≤ j → j < q → ¬ ∀ N, (fc c)^[j] 0 ∈ B.piece N 0)
    (hr : ∀ N, (fc c)^[r] 0 ∈ B.piece N 0) : q ∣ r := by
  by_contra h
  have h1 : 1 ≤ r % q := Nat.pos_of_ne_zero fun h' => h (Nat.dvd_of_mod_eq_zero h')
  refine hmin _ h1 (Nat.mod_lt _ hq1) fun N => ?_
  have h2 := B.mem_piece_iterate (t := r % q) (ret_mul B h0 hq (r / q) (N + r % q))
  rw [← Function.iterate_add_apply, Nat.mod_add_div] at h2
  exact B.mem_piece_trans (hr N) (B.mem_piece_symm h2)

end returns

variable {W : Set ℂ} {c : ℂ} {ρ : ℝ} {k₀ : ℕ} {σ : Fin k₀ → Fin k₀} {θ : Fin k₀ → ℝ} {A : Fin k₀ → ℂ} {p P n : ℕ} {J : Set ℂ}

/-- The closure of a corner contains the landing point of its ray. -/
lemma land_mem_closure_corner (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (hc : c ∈ MandelbrotSet) (hl : ∀ i, Lands c (θ i) (A i)) {M : ℕ} {i : Fin k₀}
    (h : (corner (sysGraph σ θ) (SysAngle θ) ρ M c (θ i)).Nonempty) (hρ : 0 < ρ) : A i ∈ closure (corner (sysGraph σ θ) (SysAngle θ) ρ M c (θ i)) := by
  obtain ⟨z, η, s, h1, h2, h3, h4, h5⟩ := h
  have hG : eG c = 1 := exp_green_zero_of_mem hc
  have hexp : 1 < Real.exp (ρ / 2 ^ M) := Real.one_lt_exp_iff.2 (by positivity)
  refine isClosed_closure.mem_of_tendsto (hl i) ?_
  filter_upwards [Ioo_mem_nhdsGT hexp] with t ht
  have ht' : eG c < t := by rw [hG]; exact ht.1
  refine closure_mono ?_ (F.toGraphFamily.mem_closure_of_near hcW h1 h2 ht' ht.2)
  exact fun w hw => ⟨η, t, h1, h2, ht', ht.2, hw⟩

/-- **The critical pieces do not touch the graph**, from some depth on. -/
theorem not_touch (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ) (hp : 1 ≤ p) (hk₀ : 1 ≤ k₀) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k)
    (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c (θ i) (A i)) (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) (S : SmallSet c P J) (hn : 1 ≤ n) (hnP : n < P) (hdvd : n ∣ P)
    (hAn : ∀ i, (fc c)^[n] (A i) = A i) (hne : ∀ i, ∀ k : ℤ, θ (σ^[n] i) ≠ θ i + k) (hren : ∀ q, 1 < q → Renorm c q → q ∣ n ∨ P ≤ q)
    (hK : ∀ U V, Lit.TopQL c P U V → (0 : ℂ) ∈ HC.Kf (f c)^[P] U → HC.Kf (f c)^[P] U = J) : ∃ M, 1 ≤ M ∧ ¬ FamTouch (sysGraph σ θ) ρ M c 0 := by
  by_contra hcon
  push Not at hcon
  have h₀ := exists_raySystem hc hθ hl hp hrep
  have G := F.toGraphFamily
  set B := G.base hcW hρ with hB
  have hnd : ¬ P ∣ n := fun h => absurd (Nat.le_of_dvd hn h) (by omega)
  have hland : ∀ m i, (fc c)^[m] (A i) = A (σ^[m] i) := iterate_land_of_lands hc hθ hl
  have hdom : ∀ N, (0 : ℂ) ∈ B.domain N := fun N => S.subset_domain h₀ hρ hnd hAn N S.zero
  have hP : ∀ N, (fc c)^[P] 0 ∈ B.piece N 0 := fun N => S.subset_piece h₀ hρ hnd hAn N (S.maps S.zero)
  -- one ray whose corners of all depths contain `0`
  have hcor : ∀ M, ∃ i, (0 : ℂ) ∈ corner (sysGraph σ θ) (SysAngle θ) ρ (M + 1) c (θ i) := fun M => by
    obtain ⟨θ₀, ⟨i, k, rfl⟩, h2⟩ := F.exists_corner hcW hc hρ (hdom (M + 1)) (hcon (M + 1) (by omega))
    exact ⟨i, by rwa [G.corner_congr hcW (k := k) rfl] at h2⟩
  choose e he using hcor
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber e
  have hin : ∀ M, (0 : ℂ) ∈ corner (sysGraph σ θ) (SysAngle θ) ρ M c (θ i) := fun M => by
    obtain ⟨M', hM', hle⟩ := (Set.infinite_coe_iff.1 hi).exists_gt M
    have h1 := he M'
    rw [show e M' = i from hM'] at h1
    exact antitone_nat_of_succ_le (f := fun M => corner (sysGraph σ θ) (SysAngle θ) ρ M c (θ i)) (fun M => G.corner_succ_subset hcW hρ) (by omega : M ≤ M' + 1) h1
  have hcorP : ∀ M, corner (sysGraph σ θ) (SysAngle θ) ρ M c (θ i) = B.piece M 0 := fun M => G.corner_eq hcW (hin M)
  -- the orbit goes through the corners
  have horb : ∀ l M, (fc c)^[l] 0 ∈ corner (sysGraph σ θ) (SysAngle θ) ρ M c (2 ^ l * θ i) := fun l => by
    induction l with
    | zero => intro M; simpa using hin M
    | succ l ih =>
      intro M
      have h1 := mem_image_of_mem (fc c) (ih (M + 1))
      rw [G.image_corner hcW hρ ⟨_, ih (M + 1)⟩, ← Function.iterate_succ_apply' (fc c) l 0, ← mul_assoc, ← pow_succ'] at h1
      exact h1
  have hang : ∀ l, ∃ k : ℤ, θ (σ^[l] i) = 2 ^ l * θ i + k := fun l => by
    induction l with
    | zero => exact ⟨0, by simp⟩
    | succ l ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ := hθ (σ^[l] i)
      exact ⟨2 * k + k', by rw [Function.iterate_succ_apply', hk', hk]; push_cast; ring⟩
  -- `n` is not a return
  have hretn : ¬ ∀ N, (fc c)^[n] 0 ∈ B.piece N 0 := fun h => by
    obtain ⟨k, hk⟩ := hang n
    have h1 : (fc c)^[n] 0 ∈ corner (sysGraph σ θ) (SysAngle θ) ρ 0 c (θ i) := by rw [hcorP]; exact h 0
    have h2 : (fc c)^[n] 0 ∈ corner (sysGraph σ θ) (SysAngle θ) ρ 0 c (θ (σ^[n] i)) := by rw [G.corner_congr hcW hk]; exact horb n 0
    obtain ⟨k', hk'⟩ := angle_eq_of_corner_zero h₀ hρ (by rw [← hland n i, hAn]) h1 h2
    exact hne i k' hk'
  -- the first return
  have hex : ∃ q, 1 ≤ q ∧ ∀ N, (fc c)^[q] 0 ∈ B.piece N 0 := ⟨P, S.pos, hP⟩
  obtain ⟨q, ⟨hq1, hq⟩, hmin⟩ : ∃ q, (1 ≤ q ∧ ∀ N, (fc c)^[q] 0 ∈ B.piece N 0) ∧ ∀ j, j < q → ¬ (1 ≤ j ∧ ∀ N, (fc c)^[j] 0 ∈ B.piece N 0) := by
    classical
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hqn : ¬ q ∣ n := fun ⟨k, hk⟩ => hretn fun N => by rw [hk]; exact ret_mul B hdom hq k N
  have hq1' : 1 < q := lt_of_le_of_ne hq1 fun h => hqn (h ▸ one_dvd n)
  have H : Ret c q k₀ p σ θ A ρ := ⟨hc, hq1', hk₀, hp, hρ, hθ, hper, hl, hrep, fun i => ⟨σ^[n] i, by rw [← hland n i, hAn], hne i⟩, hq, fun j h1 h2 => by
    by_contra h; push Not at h; exact hmin j h2 ⟨h1, h⟩⟩
  have hqP : q = P := le_antisymm (not_lt.1 fun h => hmin P h ⟨S.pos, hP⟩) ((hren q hq1' H.renorm).resolve_left hqn)
  subst hqP
  -- the landing point is in the small set
  obtain ⟨m, -, hm⟩ := H.exists_ql 0
  obtain ⟨U, V, hT, -, hU, h0K⟩ := hm univ isOpen_univ (subset_univ _)
  have ha : A i ∈ U := hU (by
    have h1 := land_mem_closure_corner F hcW hc hl (M := m + q) (i := i) ⟨0, hin _⟩ hρ
    rw [hcorP] at h1; exact h1)
  have hfix : (fc c)^[q] (A i) = A i := by
    obtain ⟨k, rfl⟩ := hdvd
    rw [Function.iterate_mul]; exact Function.iterate_fixed (hAn i) k
  have haJ : A i ∈ J := by
    rw [← hK U V hT h0K]
    intro k
    rw [show ((f c)^[q])^[k] (A i) = A i from Function.iterate_fixed hfix k]; exact ha
  exact S.not_periodic hnd (N := 0) haJ (hAn i)

/-! ## The critical value is separated from the critical point -/

omit J in
/-- The piece of depth `0` of a point touches the graph. -/
lemma touch_zero (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ) {i : Fin k₀} (h₀ : RaySystem c σ θ (fun i s => dynRay c (θ i) s) A)
    {z : ℂ} (hz : (c, z) ∈ famDom (sysGraph σ θ) ρ 0) : FamTouch (sysGraph σ θ) ρ 0 c z := by
  by_contra hcon
  set B := F.toGraphFamily.base hcW hρ with hB
  set D : Set ℂ := {w | green_function c w < ρ} with hD
  have hDc : IsPreconnected D := isPreconnected_sublevel_green (c := c) (by rw [(green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)]; exact hρ)
  have hA : A i ∈ sysGraph σ θ c := by rw [h₀.graph_eq]; exact ⟨i, Or.inl rfl⟩
  have hAD : A i ∈ D := by show green_function c (A i) < ρ; rw [h₀.green_alpha]; exact hρ
  have hsub : D ⊆ B.piece 0 z := by
    refine hDc.subset_of_closure_inter_subset (B.isOpen_piece 0 z) ⟨z, hz.1, B.mem_piece_self hz⟩ ?_
    rintro w ⟨hw, hwD⟩
    have hwΓ : w ∉ sysGraph σ θ c := fun h => hcon ⟨w, hw, h, by rw [pow_zero, div_one]; exact hwD⟩
    have hwB : w ∈ B.domain 0 := ⟨hwD, hwΓ⟩
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff.1 hw _ (B.isOpen_piece 0 w) (B.mem_piece_self hwB)
    rw [← B.piece_eq_of_mem hu', B.piece_eq_of_mem hu]; exact B.mem_piece_self hwB
  exact (B.piece_subset_domain 0 z (hsub hAD)).2 hA

/-- **The critical value leaves the critical nest**, if the critical pieces do not touch the graph from some depth on. -/
theorem not_ret_one (F : InnerFamily W (sysGraph σ θ) (SysAngle θ)) (hcW : c ∈ W) (hc : c ∈ MandelbrotSet) (hρ : 0 < ρ) (hp : 1 ≤ p) (hk₀ : 1 ≤ k₀) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k)
    (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c (θ i) (A i)) (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) (hdom : ∀ N, (c, (0 : ℂ)) ∈ famDom (sysGraph σ θ) ρ N) {M : ℕ}
    (hM : ¬ FamTouch (sysGraph σ θ) ρ M c 0) : ¬ ∀ N, (fc c)^[1] 0 ∈ famPiece (sysGraph σ θ) ρ N c 0 := by
  intro h1
  have h₀ := exists_raySystem hc hθ hl hp hrep
  have G := F.toGraphFamily
  set B := G.base hcW hρ with hB
  have hc1 : (fc c)^[1] 0 = c := by simp [fc_eq]
  rw [hc1] at h1
  have key : ∀ N, ∃ i, (0 : ℂ) ∈ corner (sysGraph σ θ) (SysAngle θ) ρ N c (θ i) := by
    intro N
    induction N with
    | zero =>
      obtain ⟨θ₀, ⟨i, k, rfl⟩, h2⟩ := F.exists_corner hcW hc hρ (hdom 0) (touch_zero F hcW hc hρ (i := ⟨0, hk₀⟩) h₀ (hdom 0))
      exact ⟨i, by rwa [G.corner_congr hcW (k := k) rfl] at h2⟩
    | succ N ih =>
      obtain ⟨i, hi⟩ := ih
      set i' := σ^[p - 1] i with hi'
      have hσ : σ i' = i := by rw [hi', ← Function.iterate_succ_apply' σ, show (p - 1).succ = p by omega, hper]
      obtain ⟨k, hk⟩ := hθ i'
      rw [hσ] at hk
      have hne := G.corner_nonempty hcW F.finite hc hρ (N + 1) (θ i')
      have h2 := G.image_corner hcW hρ hne
      rw [← G.corner_congr hcW hk, G.corner_eq hcW hi] at h2
      have h3 : c ∈ fc c '' corner (sysGraph σ θ) (SysAngle θ) ρ (N + 1) c (θ i') := by rw [h2]; exact h1 N
      obtain ⟨u, hu, e⟩ := h3
      have hu0 : u = 0 := by
        rw [fc_eq] at e
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination e)
      exact ⟨i', hu0 ▸ hu⟩
  obtain ⟨i, hi⟩ := key M
  refine hM ⟨A i, ?_, by rw [h₀.graph_eq]; exact ⟨i, Or.inl rfl⟩, by rw [h₀.green_alpha]; positivity⟩
  rw [← G.corner_eq hcW hi]
  exact land_mem_closure_corner F hcW hc hl ⟨_, hi⟩ hρ

end

end MLC.Necklace

import MlcUnconditional.Transplant
import Mlc.Research.RenormalizationTower
import MLC.McMB
import MLC.McLG
import MLC.LitRenH
import MlcUnconditional.Dictionary
import MlcUnconditional.Sector

/-!
# Every puzzle period is the period of a simple renormalization

This is the bridge between the two proofs. Here a renormalization is a return of the critical puzzle pieces of a finite graph of rays (`PuzzlePeriod`); in the external
proof it is a *simple* renormalization in the sense of Douady, Hubbard and McMullen (`Renorm`): the small filled Julia sets are disjoint or touch at their `β` fixed points.

* `exists_ql`: the thickening of a critical piece gives a quadratic-like map in the form `TopQL` of the external proof.
* `exists_small`: its filled Julia set `K` is in the closures of the critical pieces of *all* depths (McMullen, Theorem 5.11: a restriction has the same filled Julia set).
* **`renorm_of_puzzlePeriod`**: every puzzle period `q > 1` is in `renPeriods c`.
* **`renPeriods_infinite_or`**: at every `c ∈ M`, `M` is locally connected at `c`, by our theorem for bounded puzzle periods, or `c` has infinitely many simple renormalizations.

The proof that two images `f^i(K)`, `f^k(K)`, `i < k < q`, meet only at the images of `β`. By McMullen's Theorem 7.3 a common point `z` is a repelling fixed point of `f^q`. The two
sets are in the closures of different pieces, so an image of `z` is in the graph, and `z` is a landing point of the graph. The set `f^i(K) ∖ {z}` is on one side of the rays
of the graph at `z`, and `f^q` maps it into itself, so `f^q` fixes a ray at `z`. The only point of `K` with such a ray is `β`.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Bridge

open MLC.Quadratic MLC.Dictionary MLC.HC MLC.Lit MLC.LitRen

variable {c : ℂ} {q : ℕ}

/-- **A thickening gives a quadratic-like map of the external proof**, inside a given domain. -/
theorem topQL_of_thick (hq : 1 ≤ q) {V : Set ℂ} (hV : IsOpen V) (hsc : IsSimplyConnected V) (hb : Bornology.IsBounded V) (hj : ∀ j, 0 < j → j < q → (fc c)^[j] 0 ∉ V)
    (h0 : (fc c)^[q] 0 ∈ V) (hcl : closure (connectedComponentIn ((fc c)^[q] ⁻¹' V) 0) ⊆ V) : TopQL c q (connectedComponentIn ((fc c)^[q] ⁻¹' V) 0) V := by
  obtain ⟨g, e1, e2, e3⟩ := exists_quadraticLike hq hV hsc hb hj h0 hcl
  rw [← e1]
  have hm := g.mapsTo
  rw [e2, e3] at hm
  refine ⟨g.isOpen_dom, hV, g.simplyConnected_dom, hsc, g.isCompact_closure_dom, by rw [← e2]; exact g.closure_dom_subset, hm, fun A hA hAc => ?_, ?_, fun z hz h => ?_, fun v hv => ?_⟩
  · have := g.proper A (by rw [e2]; exact hA) hAc
    rwa [e3] at this
  · rw [e1]; exact mem_connectedComponentIn h0
  · obtain ⟨j, hjq, hj0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c z q).1 h
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact hj0
    · refine absurd (hm hz) ?_
      rw [show q = (q - j) + j by omega, Function.iterate_add_apply, hj0]
      exact hj _ (by omega) (by omega)
  · have h1 := g.degree v (by rw [e2]; exact hv)
    rw [e3] at h1
    set X : Set ℂ := g.dom ∩ (fc c)^[q] ⁻¹' {v} with hX
    show X.encard ≤ 2
    by_contra hX2
    push Not at hX2
    obtain ⟨T, hTX, hT⟩ := Set.exists_subset_encard_eq (s := X) (k := 3) (Order.add_one_le_of_lt hX2)
    have hTf : T.Finite := Set.finite_of_encard_eq_coe (k := 3) hT
    have h2 := add_order_le_of_fiber (S := g.dom) (T := hTf.toFinset) (fun z _ => ((MLC.Research.WDY.differentiable_fc c).iterate q).analyticAt z) h1
      fun z hz => ⟨(hTX (hTf.mem_toFinset.1 hz)).1, (hTX (hTf.mem_toFinset.1 hz)).2⟩
    have h3 : ∀ z ∈ hTf.toFinset, (1 : ℕ∞) ≤ analyticOrderAt (fun x => (fc c)^[q] x - v) z := fun z hz => by
      have h4 : (fc c)^[q] z = v := (hTX (hTf.mem_toFinset.1 hz)).2
      rw [Order.one_le_iff_ne_zero]
      exact ((((MLC.Research.WDY.differentiable_fc c).iterate q).analyticAt z).sub analyticAt_const).analyticOrderAt_ne_zero.2 (by simp [h4])
    have h5 := (Finset.sum_le_sum h3).trans h2
    rw [Finset.sum_const, nsmul_one, ← Set.encard_coe_eq_coe_finsetCard, hTf.coe_toFinset, hT] at h5
    exact absurd h5 (by decide)

/-- A finite graph of periodic rays at repelling points, at least two at every point, with a return of the critical pieces of all depths after `q` steps, and not before:
the data of `PuzzlePeriod c q`. -/
structure Ret (c : ℂ) (q n p : ℕ) (σ : Fin n → Fin n) (θ : Fin n → ℝ) (A : Fin n → ℂ) (ρ : ℝ) : Prop where
  hc : c ∈ MandelbrotSet
  hq : 1 < q
  hn : 1 ≤ n
  hp : 1 ≤ p
  hρ : 0 < ρ
  hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k
  hper : ∀ i, σ^[p] i = i
  hl : ∀ i, Quadratic.Lands c (θ i) (A i)
  hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖
  htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k
  hall : ∀ N, (fc c)^[q] 0 ∈ famPiece (sysGraph σ θ) ρ N c 0
  hmin : ∀ j, 1 ≤ j → j < q → ∃ N, (fc c)^[j] 0 ∉ famPiece (sysGraph σ θ) ρ N c 0

namespace Ret

variable {n p : ℕ} {σ : Fin n → Fin n} {θ : Fin n → ℝ} {A : Fin n → ℂ} {ρ : ℝ} (H : Ret c q n p σ θ A ρ)
include H

lemma sys : RaySystem c σ θ (fun i s => dynRay c (θ i) s) A := exists_raySystem H.hc H.hθ H.hl H.hp H.hrep

/-- The puzzle of the graph. -/
noncomputable def base : PuzzleBase c := H.sys.base H.hρ

lemma all (N : ℕ) : (fc c)^[q] 0 ∈ H.base.piece N 0 := H.hall N

lemma dom0 (N : ℕ) : (0 : ℂ) ∈ H.base.domain N := connectedComponentIn_nonempty_iff.1 ⟨_, H.all N⟩

lemma dom (i N : ℕ) : (fc c)^[i] 0 ∈ H.base.domain N := PuzzleBase.iterate_mem_domain (H.dom0 (N + i))

lemma min (j : ℕ) (h1 : 1 ≤ j) (h2 : j < q) : ∃ N, (fc c)^[j] 0 ∉ H.base.piece N 0 := H.hmin j h1 h2

/-- The points `f^i(0)`, `i < q`, are in different pieces. -/
lemma sep {i k : ℕ} (hik : i < k) (hk : k < q) : ∃ N, (fc c)^[i] 0 ∉ H.base.piece N ((fc c)^[k] 0) := by
  by_contra! h
  obtain ⟨N, hN⟩ := H.min (q - k + i) (by omega) (by omega)
  refine hN ?_
  have h1 := mem_image_of_mem (fc c)^[q - k] (h (N + (q - k)))
  rw [H.base.image_piece_iterate_le (Nat.le_add_left _ _) (H.dom k _), Nat.add_sub_cancel, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show q - k + k = q by omega, H.base.piece_eq_of_mem (H.all N)] at h1
  exact h1

/-- A point of the closure of a piece that is in the domain is in the piece. -/
lemma inner {N : ℕ} {x z : ℂ} (hz : z ∈ closure (H.base.piece N x)) (hzD : z ∈ H.base.domain N) : z ∈ H.base.piece N x := by
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ (H.base.isOpen_piece N z) (H.base.mem_piece_self hzD)
  rw [← H.base.piece_eq_of_mem hw', H.base.piece_eq_of_mem hw]; exact H.base.mem_piece_self hzD

/-- **The quadratic-like maps of the thickenings.** For some `m ≥ N` every neighbourhood `O` of the closure of `P_m(0)` contains a quadratic-like restriction of `f^q`
whose domain contains the closure of `P_{m+q}(0)`, with connected filled Julia set. -/
theorem exists_ql (N : ℕ) : ∃ m, N ≤ m ∧ ∀ O, IsOpen O → closure (H.base.piece m 0) ⊆ O → ∃ U V : Set ℂ, TopQL c q U V ∧ U ⊆ O ∧ closure (H.base.piece (m + q) 0) ⊆ U ∧
    (0 : ℂ) ∈ Kf (f c)^[q] U := by
  obtain ⟨m, hm, h⟩ := exists_thickening_in H.hc H.hq.le H.hn H.hp H.hρ H.hθ H.hper H.hl H.hrep H.htwo H.hall H.hmin N
  refine ⟨m, hm, fun O hO hPO => ?_⟩
  obtain ⟨V, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h O hO hPO
  have h0 : (0 : ℂ) ∈ (fc c)^[q] ⁻¹' V := connectedComponentIn_nonempty_iff.1 ⟨_, h7 0⟩
  exact ⟨_, V, topQL_of_thick H.hq.le h1 h2 h3 h5 h0 h6, (subset_closure.trans h6).trans h4, h8, fun k => by rw [← Function.iterate_mul]; exact h7 k⟩

/-- **The small filled Julia set** is in the closures of the critical pieces of all depths. -/
theorem exists_small : ∃ U V : Set ℂ, TopQL c q U V ∧ (0 : ℂ) ∈ Kf (f c)^[q] U ∧ ∀ N, Kf (f c)^[q] U ⊆ closure (H.base.piece N 0) := by
  obtain ⟨m, -, h⟩ := H.exists_ql 0
  obtain ⟨U, V, hT, -, hU, h0⟩ := h univ isOpen_univ (subset_univ _)
  refine ⟨U, V, hT, h0, fun N z hz => ?_⟩
  obtain ⟨m', hm', h'⟩ := H.exists_ql (max N (m + q))
  by_contra hzN
  have h1 : closure (H.base.piece m' 0) ⊆ closure (H.base.piece N 0) := closure_mono (H.base.piece_anti ((le_max_left _ _).trans hm') (H.dom0 _))
  have h2 : closure (H.base.piece m' 0) ⊆ closure (H.base.piece (m + q) 0) := closure_mono (H.base.piece_anti ((le_max_right _ _).trans hm') (H.dom0 _))
  obtain ⟨U', V', hT', hO, -, -⟩ := h' (U ∩ {z}ᶜ) (hT.1.inter isOpen_compl_singleton) (subset_inter (h2.trans hU) fun x hx hxz => hzN (h1 (mem_singleton_iff.1 hxz ▸ hx)))
  have h3 := McM.mcm511 _ _ _ _ _ (ql_of_top Free.Tn.hyps.riem H.hq.le hT) (ql_of_top Free.Tn.hyps.riem H.hq.le hT') (hO.trans inter_subset_left)
  rw [← h3] at hz
  exact (hO (hz 0)).2 rfl

/-- **A common point of two images of the small filled Julia set** is the image of a point of `K` at which a ray lands that is fixed by `f^q`. -/
theorem exists_fixed_ray {U V : Set ℂ} (hT : TopQL c q U V) (h0 : (0 : ℂ) ∈ Kf (f c)^[q] U) (hsm : ∀ N, Kf (f c)^[q] U ⊆ closure (H.base.piece N 0))
    (hK : IsConnected (Kf (f c)^[q] U)) {i k : ℕ} (hik : i < k) (hk : k < q) {z : ℂ} (hi : z ∈ (f c)^[i] '' Kf (f c)^[q] U) (hz : z ∈ (f c)^[k] '' Kf (f c)^[q] U) :
    (f c)^[q] z = z ∧ ∃ ϑ : ℝ, Pseudo.Lands Btt.Rb c ϑ z ∧ ∃ m : ℤ, 2 ^ q * ϑ = ϑ + m := by
  have hq0 : 0 < q := by have := H.hq; omega
  set K := Kf (f c)^[q] U with hKdef
  set B := H.base with hB
  -- the images of `K` are in the closures of the pieces
  have him : ∀ j N, (f c)^[j] '' K ⊆ closure (B.piece N ((fc c)^[j] 0)) := fun j N => by
    rintro _ ⟨x, hx, rfl⟩
    have h1 : (fc c)^[j] x ∈ closure ((fc c)^[j] '' B.piece (N + j) 0) := image_closure_subset_closure_image (continuous_iterate_fc c j) ⟨x, hsm _ hx, rfl⟩
    rwa [B.image_piece_iterate_le (Nat.le_add_left _ _) (H.dom0 _), Nat.add_sub_cancel] at h1
  have hiK : ∀ j, (fc c)^[j] 0 ∈ (f c)^[j] '' K := fun j => ⟨0, h0, rfl⟩
  obtain ⟨N, hN⟩ := H.sep hik hk
  have hne : (f c)^[i] '' K ≠ (f c)^[k] '' K := fun e => hN (H.inner (him k N (e ▸ hiK i)) (H.dom i N))
  obtain ⟨hzq, hzr⟩ := McL.almost c q U V hq0 hT hK i k (by omega) hk.le hne z ⟨hi, hz⟩
  have hzq' : (fc c)^[q] z = z := hzq
  refine ⟨hzq, ?_⟩
  -- `z` is a landing point of the graph
  have hfill : ∀ j, (f c)^[j] '' K ⊆ Prim.fill c := fun j => by
    rintro _ ⟨x, hx, rfl⟩; exact Prim.fill_iter (K_fill hq0 hT hx) j
  have hzK : z ∈ Quadratic.K c := fill_eq c ▸ hfill i hi
  have hΓ : B.Γ = sysSet (fun i s => dynRay c (θ i) s) A := H.sys.graph_eq
  have hzΓ : (fc c)^[N] z ∈ B.Γ := by
    by_contra h
    have hzD := B.mem_domain_of_mem_K hzK h
    have h1 := H.inner (him i N hi) hzD
    have h2 := H.inner (him k N hz) hzD
    refine hN ?_
    rw [← B.piece_eq_of_mem h2, B.piece_eq_of_mem h1]; exact B.mem_piece_self (H.dom i N)
  have hray : ∀ (j : Fin n) (s : ℝ), 1 < s → dynRay c (θ j) s ∉ Quadratic.K c := fun j s hs h => by
    rw [← Real.exp_log (show 0 < s by linarith), dynRay_exp H.hc _ (Real.log_pos hs)] at h
    exact (Free.Tn.hyps.dyn (M_eq ▸ H.hc)).esc (θ j) _ (Real.log_pos hs) (fill_eq c ▸ h)
  obtain ⟨j₀, hj₀⟩ : ∃ j, (fc c)^[N] z = A j := by
    rw [hΓ] at hzΓ
    obtain ⟨j, h | ⟨s, hs, h⟩⟩ := hzΓ
    · exact ⟨j, h⟩
    · have h1 := (mem_K_iterate_iff (c := c) N).2 hzK
      rw [h] at h1
      exact absurd h1 (hray j s hs)
  obtain ⟨j₁, hj₁⟩ : ∃ j, A j = z := by
    refine ⟨σ^[q * N - N] j₀, ?_⟩
    rw [← iterate_land_of_lands H.hc H.hθ H.hl, ← hj₀, ← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left N hq0), Function.iterate_mul]
    exact Function.iterate_fixed hzq' N
  -- the rays of the graph at `z`
  set Z : Set ℂ := {w | w = z ∨ ∃ j, A j = z ∧ ∃ s, 1 < s ∧ w = dynRay c (θ j) s} with hZ
  have hZΓ : Z ⊆ B.Γ := by
    rw [hΓ]
    rintro w (rfl | ⟨j, -, s, hs, rfl⟩)
    · exact ⟨j₁, Or.inl hj₁.symm⟩
    · exact ⟨j, Or.inr ⟨s, hs, rfl⟩⟩
  have hinv : ∀ m, ∀ w ∈ B.Γ, (fc c)^[m] w ∈ B.Γ := fun m w hw => by
    induction m with
    | zero => exact hw
    | succ m ih => rw [Function.iterate_succ_apply']; exact B.inv _ ih
  have hcM : c ∈ M := M_eq ▸ H.hc
  have X := Free.Tn.hyps.dyn hcM
  have hang : ∀ (m : ℕ) (j : Fin n), ∃ a : ℤ, 2 ^ m * θ j = θ (σ^[m] j) + a := fun m j => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨a, ha⟩ := ih
      obtain ⟨b, hb⟩ := H.hθ (σ^[m] j)
      exact ⟨2 * a - b, by rw [pow_succ', mul_assoc, ha, Function.iterate_succ_apply', hb]; push_cast; ring⟩
  have hl₁ : StarRot.Ld (Btt.Rb c) (θ j₁) z := hj₁ ▸ (lands_iff H.hc).1 (H.hl j₁)
  have hZr : ∀ m : ℕ, StarRot.ry (Btt.Rb c) z ((2 ^ q) ^ m * θ j₁) ⊆ Z := fun m => by
    obtain ⟨a, ha⟩ := hang (q * m) j₁
    rw [← pow_mul, ha, X.ry_add]
    rintro w (hw | ⟨t, ht, rfl⟩)
    · exact Or.inl hw
    · refine Or.inr ⟨σ^[q * m] j₁, ?_, Real.exp t, Real.one_lt_exp_iff.2 ht, (dynRay_exp H.hc _ ht).symm⟩
      rw [← iterate_land_of_lands H.hc H.hθ H.hl, hj₁, Function.iterate_mul]
      exact Function.iterate_fixed hzq' m
  -- `f^i(K) ∖ {z}` is in one component of the complement of these rays
  set K' := (f c)^[i] '' K with hK'
  have hPZ : B.piece N ((fc c)^[i] 0) ⊆ Zᶜ := fun w hw hwZ => (B.piece_subset_domain _ _ hw).2 (hinv N w (hZΓ hwZ))
  have hK'Z : K' \ {z} ⊆ Zᶜ := by
    rintro w ⟨hw, hwz⟩ (h | ⟨j, -, s, hs, rfl⟩)
    · exact hwz h
    · exact hray j s hs (fill_eq c ▸ hfill i hw)
  have hconn : IsPreconnected (B.piece N ((fc c)^[i] 0) ∪ K' \ {z}) :=
    (isPreconnected_connectedComponentIn (x := (fc c)^[i] 0) (F := B.domain N)).subset_closure subset_union_left (union_subset subset_closure (sdiff_subset.trans (him i N)))
  -- a point near `z`
  have h0' := StarRot.orbit_ne (a := c) (n := q) (y := z) fun h1 => by rw [h1, norm_zero] at hzr; linarith
  have hinj := Near.iter_locInj c q h0'
  obtain ⟨W₀, hW₀, h2⟩ := X.local_fixed_of_subset Free.Tn.hyps.jan (fill_eq c ▸ hzK) hzq hinj hl₁ ⟨p, by have := H.hp; omega, by
    obtain ⟨a, ha⟩ := hang p j₁
    exact ⟨a, by rw [ha, H.hper]; ring⟩⟩ hZr
  obtain ⟨W, hW, hWi⟩ := hinj
  have hz0 : z ≠ (fc c)^[i] 0 := fun h => (H.dom i 0).2 (by rw [← h]; exact hZΓ (Or.inl rfl))
  have hK'c : IsPreconnected K' := hK.isPreconnected.image _ (continuous_iterate_fc c i).continuousOn
  obtain ⟨u, ⟨hu1, hu2⟩, hu3, hu4⟩ := acc hK'c hi (hiK i) hz0 (inter_mem hW₀ hW)
  have hFu : (f c)^[q] u ≠ z := fun h3 => hu4 (hWi hu2 (mem_of_mem_nhds hW) (h3.trans hzq.symm))
  have hFuK : (f c)^[q] u ∈ K' := by
    obtain ⟨x, hx, rfl⟩ := hu3
    exact ⟨(f c)^[q] x, Kf_maps hx, by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]⟩
  exact h2 u hu1 (hfill i hu3) hu4 (hconn.subset_connectedComponentIn (Or.inr ⟨hu3, hu4⟩) (union_subset hPZ hK'Z) (Or.inr ⟨hFuK, hFu⟩))

/-- **The renormalization of a return is simple.** -/
theorem renorm : Renorm c q := by
  have hq0 : 0 < q := by have := H.hq; omega
  obtain ⟨U, V, hT, h0, hsm⟩ := H.exists_small
  have hK : IsConnected (Kf (f c)^[q] U) := ⟨⟨0, h0⟩, McL.QE.conn (ql_of_top Free.Tn.hyps.riem hq0 hT) (continuous_iterate_fc c q) (Pseudo.isOpenMap_iter c q) h0⟩
  obtain ⟨β, b1, b2, b3, b4⟩ := Free.Tn.hyps.one_point Str.strExists hq0 hT hK
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩ := hT
  have hT : TopQL c q U V := ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11⟩
  refine ⟨H.hq, U, V, β, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, hK, b1, b2, b3, fun i k hik hk z hz => ?_⟩
  obtain ⟨hzq, ϑ, hϑ, m, hm⟩ := H.exists_fixed_ray hT h0 hsm hK hik hk hz.1 hz.2
  have key : ∀ j ≤ q, z ∈ (f c)^[j] '' Kf (f c)^[q] U → z = (f c)^[j] β := fun j hj hzj => by
    obtain ⟨x, hx, hxz⟩ := hzj
    have h1 : (f c)^[q - j] z ∈ Kf (f c)^[q] U := by
      rw [← hxz, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]; exact Kf_maps hx
    have h2 := b4 (2 ^ (q - j) * ϑ) ⟨2 ^ (q - j) * m, by push_cast; linear_combination (2 : ℝ) ^ (q - j) * hm⟩ _ h1 ((Free.Tn.hyps.dyn (M_eq ▸ H.hc)).ld_iter hϑ (q - j))
    rw [← h2, ← Function.iterate_add_apply, Nat.add_sub_cancel' hj, hzq]
  exact ⟨key i (by omega) hz.1, key k hk.le hz.2⟩

end Ret

/-- **Every puzzle period `q > 1` is the period of a simple renormalization.** -/
theorem renorm_of_puzzlePeriod (hc : c ∈ MandelbrotSet) (hq : 1 < q) (h : PuzzlePeriod c q) : Renorm c q := by
  obtain ⟨-, n, σ, θ, A, p, ρ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact Ret.renorm ⟨hc, hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **The dichotomy.** At every `c ∈ M` either `M` is locally connected at `c`, by the theorem of this repository for bounded puzzle periods, or `f_c` has infinitely many
simple renormalizations. -/
theorem renPeriods_infinite_or (hc : c ∈ MandelbrotSet) : MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ ∨ (renPeriods c).Infinite := by
  by_cases h : ∃ D, ∀ q, PuzzlePeriod c q → q ≤ D
  · obtain ⟨D, hD⟩ := h
    obtain ⟨P⟩ := nonempty_parameterRealization_of_puzzlePeriods_le hc hD (MLC.Research.ReturnBudget.ofBound 1 one_pos)
    exact Or.inl (P.locallyConnectedAt hc (MLC.Research.ReturnBudget.ofBound_linearLossControl 1 one_pos))
  · push Not at h
    refine Or.inr (Set.infinite_of_forall_exists_gt fun D => ?_)
    obtain ⟨q, h1, h2⟩ := h (D + 1)
    exact ⟨q, renorm_of_puzzlePeriod hc (by omega) h1, by omega⟩

end MLC.Bridge

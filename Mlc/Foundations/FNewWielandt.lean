import Mlc.Foundations.FNewWalk
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wielandt's exponent theorem for primitive relations

Let `R` be a relation on a finite type `V` with `M = card V` elements. `R` is **primitive** if
there is `k > 0` such that every point reaches every point by a walk of exact length `k`
(the digraph of a primitive matrix: Seneta, *Non-negative matrices and Markov chains*, Def. 1.1;
Brualdi–Ryser, *Combinatorial matrix theory*, §3.5).

**Theorem (Wielandt 1950).** If `R` is primitive, every point reaches every point by a walk of
exact length `n` for every `n ≥ (M - 1)^2 + 1` (`MLC.Foundations.New.wielandt`).

The proof is the classical one (Dulmage–Mendelsohn; Brualdi–Ryser Thm 3.5.6): let `s` be the
shortest length of a closed walk. Its points are `s` distinct points `S`, and `s ≤ M - 1` when
`M ≥ 2` (if `s = M`, every edge follows the cycle, and the relation is a rotation, which is
imprimitive). Every point reaches `S` in exactly `t` steps for every `t ≥ M - s` (growth of the
backward reachable sets), and every point of `S` reaches every point in exactly `s (M - 1)` steps
(growth of the reachable sets of the `s`-th power, in which the points of `S` have loops). Hence
walks of every length `n ≥ (M - s) + s (M - 1)`, and `(M - s) + s (M - 1) ≤ (M - 1)^2 + 1`.

We also prove that a functional relation (a rotation, or any permutation) on at least two points
is imprimitive (`not_isPrimitiveRel_of_functional`).
-/

namespace MLC.Foundations.New

variable {V : Type*} {R : V → V → Prop}

/-- A relation is primitive if some positive length joins every pair of points by a walk. -/
def IsPrimitiveRel (R : V → V → Prop) : Prop :=
  ∃ k, 0 < k ∧ ∀ x y, Reach R k x y

/-- Non-vacuity: the complete relation on any type is primitive. -/
theorem isPrimitiveRel_top : IsPrimitiveRel (fun _ _ : V => True) :=
  ⟨1, one_pos, fun _ _ => reach_one.2 trivial⟩

theorem IsPrimitiveRel.exists_pred (h : IsPrimitiveRel R) (y : V) : ∃ z, R z y := by
  obtain ⟨k, hk, hall⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨z, -, hz⟩ := hall y y
  exact ⟨z, hz⟩

/-- A primitive relation joins all pairs by walks of every length beyond some `k > 0`. -/
theorem IsPrimitiveRel.eventually (h : IsPrimitiveRel R) :
    ∃ k, 0 < k ∧ ∀ m, k ≤ m → ∀ x y, Reach R m x y := by
  have hp := h.exists_pred
  obtain ⟨k, hk, hall⟩ := h
  exact ⟨k, hk, fun m hm => reach_of_le hp hall hm⟩

/-- A functional relation (each point has exactly the successor `σ x`) on a type with two distinct
points is imprimitive. In particular the transition relation of a rotation of the sides is
imprimitive. -/
theorem not_isPrimitiveRel_of_functional (σ : V → V) {a b : V} (hab : a ≠ b) :
    ¬ IsPrimitiveRel (fun x y => y = σ x) := by
  rintro ⟨k, -, hall⟩
  have key : ∀ n x y, Reach (fun x y => y = σ x) n x y → y = σ^[n] x := by
    intro n
    induction n with
    | zero => intro x y h; simpa using h.symm
    | succ n ih =>
      intro x y h
      obtain ⟨z, hz, hzy⟩ := h
      rw [hzy, ih x z hz, Function.iterate_succ_apply']
  exact hab ((key k a a (hall a a)).trans (key k a b (hall a b)).symm)

/-- `(i + 1) mod s` in terms of `i mod s`. -/
private theorem mod_succ_cases (i s : ℕ) (hs : 0 < s) :
    (i + 1) % s = i % s + 1 ∨ (i % s + 1 = s ∧ (i + 1) % s = 0) := by
  have h1 := Nat.div_add_mod i s
  have h2 := Nat.mod_lt i hs
  generalize hq : s * (i / s) = q at h1
  rcases Nat.lt_or_ge (i % s + 1) s with h | h
  · left
    have : i + 1 = s * (i / s) + (i % s + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · right
    refine ⟨by omega, ?_⟩
    have : i + 1 = s * (i / s + 1) := by rw [Nat.mul_add, hq]; omega
    rw [this, Nat.mul_mod_right]

/-- The arithmetic of the final bound: `(M - s) + s (M - 1) ≤ (M - 1)^2 + 1`. -/
private theorem wielandt_arith {s M : ℕ} (hs : 1 ≤ s) (hsM : s ≤ M) (hM : 2 ≤ M → s ≤ M - 1) :
    (M - s) + s * (M - 1) ≤ (M - 1) ^ 2 + 1 := by
  rcases Nat.lt_or_ge M 2 with h | h
  · have : s = 1 := by omega
    have : M = 1 := by omega
    subst_vars; norm_num
  · obtain ⟨d, rfl⟩ : ∃ d, M = s + d + 1 := ⟨M - s - 1, by have := hM h; omega⟩
    have e1 : s + d + 1 - s = d + 1 := by omega
    have e2 : s + d + 1 - 1 = s + d := by omega
    rw [e1, e2]
    nlinarith

variable [Fintype V] [DecidableEq V]

/-- **Wielandt's theorem** (H. Wielandt, *Unzerlegbare, nicht negative Matrizen*, Math. Z. 52
(1950); Brualdi–Ryser Thm 3.5.6). For a primitive relation on a finite type with `M` points,
every point reaches every point by a walk of exact length `n`, for every `n ≥ (M - 1)^2 + 1`. -/
theorem wielandt (h : IsPrimitiveRel R) {n : ℕ} (hn : (Fintype.card V - 1) ^ 2 + 1 ≤ n)
    (x y : V) : Reach R n x y := by
  set M := Fintype.card V with hMdef
  obtain ⟨k, hk0, hk⟩ := h.eventually
  -- the shortest closed walk
  have hex : ∃ s, 0 < s ∧ ∃ v, Reach R s v v := ⟨k, hk0, x, hk k le_rfl x x⟩
  classical
  obtain ⟨s, hsdef⟩ : ∃ s, s = Nat.find hex := ⟨_, rfl⟩
  have hspec := Nat.find_spec hex
  rw [← hsdef] at hspec
  obtain ⟨hs0, v₀, hv₀⟩ := hspec
  have hmin : ∀ m, 0 < m → ∀ v, Reach R m v v → s ≤ m :=
    fun m hm v hv => hsdef ▸ Nat.find_min' hex ⟨hm, v, hv⟩
  obtain ⟨c, hc0, hcs, hc⟩ := exists_seq_of_reach hv₀
  -- the periodic extension `e` of the closed walk
  set e : ℕ → V := fun i => c (i % s) with hedef
  have e_succ : ∀ i, e (i + 1) = c (i % s + 1) := by
    intro i
    rcases mod_succ_cases i s hs0 with h | ⟨h1, h2⟩
    · simp only [hedef, h]
    · simp only [hedef, h2, h1, hc0, hcs]
  have he : ∀ i, R (e i) (e (i + 1)) := fun i => by
    rw [e_succ]; exact hc _ (Nat.mod_lt _ hs0)
  have e_mod : ∀ i, e (i % s) = e i := fun i => by simp only [hedef, Nat.mod_mod]
  have e_per : ∀ i m, e (i + s * m) = e i := fun i m => by
    simp only [hedef, Nat.add_mul_mod_self_left]
  have e_lt : ∀ i, i < s → e i = c i := fun i hi => by simp only [hedef, Nat.mod_eq_of_lt hi]
  have e_closed : ∀ i m, Reach R (s * m) (e i) (e i) := fun i m => by
    simpa [e_per] using reach_of_seq e he i (s * m)
  -- distinct points on the shortest cycle
  have e_inj : ∀ i j, i < j → j < s → e i ≠ e j := by
    intro i j hij hjs heq
    have hw := reach_of_seq e he i (j - i)
    rw [show i + (j - i) = j by omega, ← heq] at hw
    have := hmin (j - i) (by omega) _ hw
    omega
  set S : Finset V := (Finset.range s).image e with hSdef
  have hScard : S.card = s := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact e_inj i j h hj hij
    · exact e_inj j i h hi hij.symm
  have mem_S : ∀ i, e i ∈ S := fun i => by
    rw [← e_mod]; exact Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.mod_lt _ hs0))
  have S_cases : ∀ u ∈ S, ∃ i, u = e i := by
    intro u hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    exact ⟨i, rfl⟩
  have hsM : s ≤ M := hScard ▸ Finset.card_le_univ S
  -- `s ≤ M - 1` when `M ≥ 2`: otherwise the relation is a rotation
  have hsM1 : 2 ≤ M → s ≤ M - 1 := by
    intro hM2
    by_contra hcon
    have hsEq : s = M := by omega
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
    have edge : ∀ i, i < s → ∀ w, R (e i) w → w = e (i + 1) := by
      intro i hi w hw
      obtain ⟨j', hj'⟩ := S_cases w (hSuniv ▸ Finset.mem_univ w)
      set j := j' % s with hjdef
      have hj : w = e j := by rw [hj', hjdef, e_mod]
      have hjs : j < s := Nat.mod_lt _ hs0
      set L := (i + s - j) % s with hLdef
      have hLs : L < s := Nat.mod_lt _ hs0
      have hjL : e (j + L) = e i := by
        rw [← e_mod (j + L), hLdef, Nat.add_mod_mod, show j + (i + s - j) = i + s * 1 by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      have hw' := reach_of_seq e he j L
      rw [hjL] at hw'
      have hcl : Reach R (L + 1) (e j) (e j) := ⟨e i, hw', hj ▸ hw⟩
      have := hmin (L + 1) (by omega) _ hcl
      have hL : (i + s - j) % s = s - 1 := by omega
      rw [hj, ← e_mod (i + 1), ← e_mod j]
      congr 1
      have : (i + 1) % s = ((i + s - j) + (j + 1)) % s := by
        rw [show i + s - j + (j + 1) = (i + 1) + s * 1 by omega, Nat.add_mul_mod_self_left]
      rw [this, ← Nat.mod_add_mod, hL, show s - 1 + (j + 1) = j + s * 1 by omega,
        Nat.add_mul_mod_self_left]
    have hfun : ∀ m z, Reach R m (e 0) z → z = e m := by
      intro m
      induction m with
      | zero => intro z hz; exact hz.symm
      | succ m ih =>
        intro z hz
        obtain ⟨w, hw, hwz⟩ := hz
        rw [ih w hw, ← e_mod m] at hwz
        have := edge (m % s) (Nat.mod_lt _ hs0) z hwz
        rw [this, e_succ, e_succ, Nat.mod_mod]
    have h00 := hfun k (e 0) (hk k le_rfl _ _)
    have h01 := hfun k (e 1) (hk k le_rfl _ _)
    exact e_inj 0 1 one_pos (by omega) (h00.trans h01.symm)
  -- every point reaches `S` in exactly `M - s` steps
  set T : ℕ → Finset V := fun t => Finset.univ.filter (fun x => ∃ u ∈ S, Reach R t x u)
    with hTdef
  have hT0 : T 0 = S := by
    ext u; simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and, reach_zero]
    exact ⟨fun ⟨w, hw, huw⟩ => huw ▸ hw, fun hu => ⟨u, hu, rfl⟩⟩
  have hTmono : ∀ t, T t ⊆ T (t + 1) := by
    intro t z hz
    simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    obtain ⟨u, hu, hzu⟩ := hz
    obtain ⟨i, rfl⟩ := S_cases u hu
    exact ⟨e (i + 1), mem_S _, e i, hzu, he i⟩
  have hTstop : ∀ t, T (t + 1) = T t → T t = Finset.univ := by
    intro t heq
    have closed : ∀ a b, R a b → b ∈ (T t : Set V) → a ∈ (T t : Set V) := by
      intro a b hab hb
      simp only [hTdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
      obtain ⟨u, hu, hbu⟩ := hb
      have : a ∈ T (t + 1) := by
        simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, hu, reach_succ'.2 ⟨b, hab, hbu⟩⟩
      rw [heq] at this; exact this
    have he0 : e 0 ∈ (T t : Set V) := by
      simp only [hTdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨e (0 + t), mem_S _, reach_of_seq e he 0 t⟩
    exact Finset.eq_univ_of_forall fun a =>
      mem_of_reach_of_pred_closed closed (hk k le_rfl a (e 0)) he0
  have hTuniv : T (M - s) = Finset.univ :=
    eq_univ_of_growth T hTmono hTstop (by rw [hT0, hScard]; omega)
  have toS : ∀ t, M - s ≤ t → ∀ a, ∃ i, Reach R t a (e i) := by
    intro t ht a
    have ha : a ∈ T (M - s) := hTuniv ▸ Finset.mem_univ a
    simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨u, hu, hau⟩ := ha
    obtain ⟨i, rfl⟩ := S_cases u hu
    refine ⟨i + (t - (M - s)), ?_⟩
    have := hau.trans (reach_of_seq e he i (t - (M - s)))
    rwa [show M - s + (t - (M - s)) = t by omega] at this
  -- every point of `S` reaches every point in exactly `s (M - 1)` steps
  have fromS : ∀ i b, Reach R (s * (M - 1)) (e i) b := by
    intro i
    set U : ℕ → Finset V := fun m => Finset.univ.filter (fun b => Reach R (s * m) (e i) b)
      with hUdef
    have hU0 : (U 0).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨e i, ?_⟩
      ext b; simp [hUdef, eq_comm]
    have hUmono : ∀ m, U m ⊆ U (m + 1) := by
      intro m b hb
      simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      have := (e_closed i 1).trans hb
      rwa [show s * 1 + s * m = s * (m + 1) by ring] at this
    have hUstop : ∀ m, U (m + 1) = U m → U m = Finset.univ := by
      intro m heq
      have step : ∀ a b, a ∈ U m → Reach R s a b → b ∈ U m := by
        intro a b ha hab
        simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have : b ∈ U (m + 1) := by
          simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and]
          have := ha.trans hab
          rwa [show s * m + s = s * (m + 1) by ring] at this
        rwa [heq] at this
      have steps : ∀ q a b, a ∈ U m → Reach R (s * q) a b → b ∈ U m := by
        intro q
        induction q with
        | zero => intro a b ha hab; exact (show a = b from hab) ▸ ha
        | succ q ih =>
          intro a b ha hab
          rw [show s * (q + 1) = s * q + s by ring, reach_add] at hab
          obtain ⟨w, hw, hwb⟩ := hab
          exact step w b (ih a w ha hw) hwb
      have hei : e i ∈ U m := by
        simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact e_closed i m
      refine Finset.eq_univ_of_forall fun b => steps k (e i) b hei ?_
      exact hk (s * k) (Nat.le_mul_of_pos_left k hs0) _ _
    have := eq_univ_of_growth U hUmono hUstop (k := M - 1) (by rw [hU0]; omega)
    intro b
    have hb : b ∈ U (M - 1) := this ▸ Finset.mem_univ b
    simpa [hUdef] using hb
  -- assemble
  have harith := wielandt_arith (Nat.one_le_iff_ne_zero.2 hs0.ne') hsM hsM1
  have hle : M - s + s * (M - 1) ≤ n := le_trans harith hn
  obtain ⟨i, hxi⟩ := toS (n - s * (M - 1)) (by generalize s * (M - 1) = A at hle ⊢; omega) x
  have := hxi.trans (fromS i y)
  rwa [show n - s * (M - 1) + s * (M - 1) = n by generalize s * (M - 1) = A at hle ⊢; omega]
    at this

end MLC.Foundations.New

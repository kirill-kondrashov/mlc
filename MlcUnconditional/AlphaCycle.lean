import MlcUnconditional.Primitive
import MLC.TnID

/-!
# The rays at the point `α` of a renormalization, and the small sets of a primitive copy

* **`exists_alpha_ray`**: let `c` be the point `c'` of the copy of the word `v`, of period `n`, and let the fixed point `α` of `f_{c'}` repel. Then a periodic ray `θ` of `f_c` lands at a point `z` with
  `f_c^n(z) = z`, and the ray `2^n θ` is another one: at least two rays land at `z`. For the empty word this is the root of unity of the rays at `α`; for the other words the angle is carried by the
  tuning (`TnI.angle_T` of Kurik's project).
* **`exists_smallSet`**: at a point of a primitive copy of period `P` there is a connected set `J ∋ 0` in the filled Julia set, invariant under `f_c^P`, whose images `f_c^j(J)`, `j < P`, are disjoint.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Necklace

open Quadratic Dictionary MLC.Research.WG1

/-- The rays at the fixed point `α`, if it repels: a periodic ray that is not fixed. -/
lemma exists_ray_at_alpha (c : M) (h : 1 < ‖Quadratic.mult c‖) : ∃ (θ : ℝ) (m : ℕ), 1 ≤ m ∧ (∃ j : ℤ, (2 : ℝ) ^ m * θ = θ + j) ∧ (∀ j : ℤ, 2 * θ ≠ θ + j) ∧ Quadratic.Lands c θ (Quadratic.mult c / 2) := by
  have hc : (c : ℂ) ∈ MandelbrotSet := (toQ c).2
  have h1 : 1 < ‖deriv ((fc c)^[1]) (Quadratic.mult c / 2)‖ := by rwa [deriv_iterate_one_alpha]
  have h2 := cycleRoot_cycleMap (ζ := fun c => Quadratic.mult c / 2) (c := toQ c) (n := 1) h1 (alpha_fixed c).1 (alpha_fixed c).2
  have h3 : cardioidMap (toQ c) ≠ 1 := cardioidMap_ne_one (c := toQ c) h
  have h4 := h2.pow_eq_one hc (alpha_fixed c).1 h1
  obtain ⟨θ, m, w, hm, ⟨j, hj⟩, hmin, hl, hw, hx⟩ := h2
  refine ⟨θ, m, hm, ⟨j, by simpa using hj⟩, fun k hk => ?_, hl⟩
  have hdvd : 1 * m ∣ 1 := hmin 1 ⟨k, by simpa using hk⟩
  have hm1 : m = 1 := by simpa using Nat.dvd_one.1 (by simpa using hdvd)
  subst hm1
  have h5 := (rayTurn_spec hc (alpha_fixed c).1 h1 le_rfl ⟨j, hj⟩ hmin hl hw).1
  rw [pow_one] at h5
  exact h3 (hx.trans h5)

/-- The two integers of a portrait. -/
lemma exists_ends {n : ℕ} {t t' : ℝ} {r : ℂ} (P : Tun.Po n t t' r) : ∃ A B : ℕ, TnI.Ends n A B t t' := by
  have hQ : (0 : ℝ) < 2 ^ n - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two (Tn.npos P).ne')
  have key : ∀ {x : ℝ}, 0 < x → (∃ m : ℤ, 2 ^ n * x = x + m) → ∃ A : ℕ, (A : ℝ) = (2 ^ n - 1) * x := fun {x} hx ⟨m, hm⟩ => by
    have h1 : (m : ℝ) = (2 ^ n - 1) * x := by linear_combination -hm
    have h2 : (0 : ℝ) < m := h1 ▸ mul_pos hQ hx
    have h3 : 0 < m := by exact_mod_cast h2
    refine ⟨m.toNat, ?_⟩
    rw [← h1]; exact_mod_cast Int.toNat_of_nonneg h3.le
  obtain ⟨A, hA⟩ := key P.pos P.per
  obtain ⟨B, hB⟩ := key (P.pos.trans P.lt) P.per'
  exact ⟨A, B, TnI.ends_of P hA hB⟩

/-- **At least two rays at the point `α` of a renormalization.** `c` is the point `c'` of the copy of the word `v`. -/
theorem exists_alpha_ray (v : List T.P) (c' : M) (hα : 1 < ‖Quadratic.mult c'‖) : ∃ (θ : ℝ) (m : ℕ) (z : ℂ), 1 ≤ m ∧ (∃ j : ℤ, (2 : ℝ) ^ m * θ = θ + j) ∧
    (∀ j : ℤ, (2 : ℝ) ^ T.wordPeriod v * θ ≠ θ + j) ∧ Quadratic.Lands (T.comp v c' : M) θ z ∧ (fc (T.comp v c' : M))^[T.wordPeriod v] z = z := by
  obtain ⟨θ₀, m, hm, ⟨j, hj⟩, hne, hl⟩ := exists_ray_at_alpha c' hα
  rcases List.eq_nil_or_concat v with rfl | ⟨w, i, rfl⟩
  · exact ⟨θ₀, m, _, hm, ⟨j, hj⟩, by simpa [TuningData.wordPeriod] using hne, hl, by simpa [TuningData.wordPeriod, TuningData.comp] using fc_alpha (c' : ℂ)⟩
  rw [List.concat_eq_append]
  set v := w ++ [i] with hv
  set n := T.wordPeriod v with hn
  have S := Free.Tn.sys Free.Tn.dht
  obtain ⟨t, t', P, H, -⟩ := Free.Tn.Sys.word S Free.Tn.dht w i
  have hcq : c' ≠ Tun.q4 := fun h => by
    have h1 : (c' : ℂ) = 1 / 4 := congrArg Subtype.val h
    have h2 : Quadratic.mult (1 / 4) = 1 := by
      have := mult_paramOfMultiplier (l := 1) (by simp)
      rwa [show paramOfMultiplier 1 = 1 / 4 by norm_num [paramOfMultiplier]] at this
    rw [h1, h2, norm_one] at hα; exact lt_irrefl _ hα
  set c := T.comp v c' with hc
  have hcM : (c : ℂ) ∈ M := c.2
  have hC : (c : ℂ) ∈ Tun.Co n t t' (T.root v) := by rw [← H.img]; exact ⟨_, ⟨c', rfl⟩, rfl⟩
  have hr : (c : ℂ) ≠ T.root v := fun h => hcq (H.inj (Subtype.ext (h.trans H.root.symm)))
  obtain ⟨y, y', K, Φ, bb, ε, Nb, α, U', U, e, ψ₀, N₀, B₀, Q⟩ := Pb.exists_act P hC hr (H.cls c' (Or.inl hcq))
  obtain ⟨A, B, E⟩ := exists_ends P
  -- the digits of the angle
  have hint : ∀ k : ℤ, θ₀ ≠ k := fun k hk => hne k (by rw [hk]; ring)
  set u := Int.fract θ₀ with hu
  have hu' : u = θ₀ + ((-⌊θ₀⌋ : ℤ) : ℝ) := by rw [hu, Int.fract]; push_cast; ring
  have hu0 : 0 < u := lt_of_le_of_ne (Int.fract_nonneg _) fun h => hint ⌊θ₀⌋ (by rw [hu'] at h; push_cast at h; linarith)
  obtain ⟨a, ha, hau, a0, a1⟩ := TnI.bin' (by omega : 0 < m) hu0 (Int.fract_lt_one _) ⟨j - (2 ^ m - 1) * ⌊θ₀⌋, by rw [hu']; push_cast; linear_combination hj⟩
  have hl' : Pseudo.Lands Btt.Rb c' (TnI.T 1 0 1 a m) (Quadratic.mult c' / 2) := by
    rw [← hau, hu']
    exact (lands_iff (toQ c').2).1 (hl.add_int _)
  set θ := TnI.T n A B a m with hθ
  have hper := TnI.T_per E ha
  obtain ⟨z, hz⟩ := TnI.per_land hcM (Nat.mul_pos E.hn ha.pos) hper
  have hzK : z ∈ K := TnI.K_of Q (Q.X.A.land_K hz) (TnI.orb_in hcM Q.X.A E ha a0 a1 hz)
  have hψ := tendsto_nhds_unique (TnI.angle_T Q E ha hzK hz) hl'
  refine ⟨θ, n * m, z, Nat.mul_pos E.hn ha.pos, hper, fun k hk => ?_, (lands_iff (toQ c).2).2 hz, ?_⟩
  · obtain ⟨k', hk'⟩ := TnI.T_iter E ha 1
    rw [mul_one] at hk'
    have h1 := TnI.T_bd E ha
    have h2 := TnI.T_bd E (ha.sh 1)
    have hlen : t' - t < 1 := by linarith [P.pos, P.lt_one]
    have h3 : TnI.T n A B (TnI.sh a 1) m = θ + ((k + k' : ℤ) : ℝ) := by rw [← hk', ← hθ, hk]; push_cast; ring
    have h4 : k + k' = 0 := by
      rw [h3] at h2
      have h5 : ((k + k' : ℤ) : ℝ) < 1 := by linarith [h1.1, h2.2]
      have h6 : (-1 : ℝ) < ((k + k' : ℤ) : ℝ) := by linarith [h1.2, h2.1]
      have h5 : k + k' < 1 := by exact_mod_cast h5
      have h6 : -1 < k + k' := by exact_mod_cast h6
      omega
    rw [h4, Int.cast_zero, add_zero] at h3
    have h7 := TnI.T_inj E (ha.sh 1) ha (TnI.sh_not ha a1 1) a1 h3
    have h8 : ∀ i, a i = a 0 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [← ih, ← congrFun h7 i, TnI.sh, add_comm]
    rcases ha.bit 0 with h | h
    · exact a0 fun i => (h8 i).trans h
    · exact a1 fun i => (h8 i).trans h
  · have h1 := (TnI.psi_conj Q hzK 1)
    rw [mul_one, Function.iterate_one, hψ] at h1
    refine TnI.psi_inj Q h1.1 hzK ?_
    exact h1.2.symm.trans ((fc_alpha (c' : ℂ)).trans hψ.symm)

/-- **The small sets of a primitive copy.** -/
theorem exists_smallSet (w : List T.P) {i : T.P} (hi : ¬ T.satellite i) (y : M) : ∃ J : Set ℂ, IsConnected J ∧ (0 : ℂ) ∈ J ∧ J ⊆ Quadratic.K (T.comp (w ++ [i]) y : M) ∧
    MapsTo (fc (T.comp (w ++ [i]) y : M))^[T.wordPeriod (w ++ [i])] J J ∧
    (∀ a < T.wordPeriod (w ++ [i]), ∀ b < T.wordPeriod (w ++ [i]), a ≠ b → Disjoint ((fc (T.comp (w ++ [i]) y : M))^[a] '' J) ((fc (T.comp (w ++ [i]) y : M))^[b] '' J)) ∧
    ∀ U V, Lit.TopQL (T.comp (w ++ [i]) y : M) (T.wordPeriod (w ++ [i])) U V → (0 : ℂ) ∈ HC.Kf (f (T.comp (w ++ [i]) y : M))^[T.wordPeriod (w ++ [i])] U →
      HC.Kf (f (T.comp (w ++ [i]) y : M))^[T.wordPeriod (w ++ [i])] U = J := by
  obtain ⟨U, V, N, ψ, β, D, -, h⟩ := Free.Tn.Sys.hdat (Free.Tn.sys Free.Tn.dht) Free.Tn.dht w i (y := y) (Or.inr hi)
  have hp : 0 < T.wordPeriod (w ++ [i]) := Annul.wordPeriod_pos _
  have hβ : ¬ Function.minimalPeriod (f (T.comp (w ++ [i]) y : M)) β < T.wordPeriod (w ++ [i]) := fun h' => hi (h.2 h')
  refine ⟨_, D.dat.conn, D.dat.zero, ?_, fun z hz => HC.Kf_maps hz, fun a ha b hb hab => ?_, fun U' V' h1 h2 => ?_⟩
  · rw [← fill_eq]
    exact LitRen.K_fill hp D.dat.ql
  · refine disjoint_left.2 fun z h1 h2 => hβ ?_
    obtain ⟨e1, e2⟩ := D.dat.rule a ha b hb hab z ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · by_contra hcon
      exact disjoint_left.1 (Tn.hdat_dis hp D.dat hcon a b hlt hb) h1 h2
    · by_contra hcon
      exact disjoint_left.1 (Tn.hdat_dis hp D.dat hcon b a hlt ha) h2 h1
  · have hQ := LitRen.ql_of_top Free.Tn.hyps.riem hp D.dat.ql
    have hQ' := LitRen.ql_of_top Free.Tn.hyps.riem hp h1
    exact (McL.mcM71 _ _ _ _ _ _ hp hQ hQ' D.dat.zero D.dat.conn h2).symm

end MLC.Necklace

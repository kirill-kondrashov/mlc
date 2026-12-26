import Mlc.Research.RepPairs

/-!
# A characteristic pair that cuts one class of an orbit off

Let `0` and `ζ` be regular points of `f_c`, `c ∈ M` (`RegPt`), such that no repelling pair separates `ζ` from the critical value `c`. This is so for a point `ζ` of a
parabolic cycle (`exists_value_point`), and for `ζ = c`, if the critical orbit does not fall on a repelling cycle. `CycleClasses c ζ d` says that repelling pairs
separate `f^i(ζ)` from `f^j(ζ)` if and only if `i ≢ j` modulo `d`, with `d ≥ 2`.

* `exists_single`: there is a pair with exactly one class on its side. It is a pair with the smallest number of classes on its side (`RepPair.split`).
* `exists_single_value`: there is such a pair for the class of `ζ`. If the class of `f^{i+1}(ζ)` is alone on the side and `i + 1 ≢ 0`, `c` is not on this side, so
  the pair lifts, and the class of `f^i(ζ)` is alone on the side of one of the two lifts.
* **`exists_outer_charPair`**: there is a characteristic pair with the class of `ζ` alone on its side.

By hand: no source was used. In the literature this is a statement on the characteristic point of a Hubbard tree. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c ζ : ℂ} {d : ℕ} {a b : ℝ} {v : ℂ}

/-- Repelling pairs separate the points of the orbit of `ζ` modulo `d`, and `ζ` is not separated from `c`. -/
structure CycleClasses (c ζ : ℂ) (d : ℕ) : Prop where
  reg : RegPt c ζ
  val : ∀ a b v, RepPair c a b v → (PtSide (psiU c) a b v c ↔ PtSide (psiU c) a b v ζ)
  two : 2 ≤ d
  sep : ∀ i j, ¬ i ≡ j [MOD d] → ∃ a b v, RepPair c a b v ∧ PtSide (psiU c) a b v ((fc c)^[i] ζ) ∧ ¬ PtSide (psiU c) a b v ((fc c)^[j] ζ)
  same : ∀ i j, i ≡ j [MOD d] → ∀ a b v, RepPair c a b v → PtSide (psiU c) a b v ((fc c)^[i] ζ) → PtSide (psiU c) a b v ((fc c)^[j] ζ)

/-- The class of `f^i(ζ)` is alone on the side `(a, b)`. -/
def Single (c ζ : ℂ) (d i : ℕ) (a b : ℝ) (v : ℂ) : Prop :=
  PtSide (psiU c) a b v ((fc c)^[i] ζ) ∧ ∀ j, PtSide (psiU c) a b v ((fc c)^[j] ζ) → j ≡ i [MOD d]

namespace CycleClasses

variable (C : CycleClasses c ζ d) (hc : c ∈ MandelbrotSet)
include C hc

/-- **An innermost pair.** -/
theorem exists_single : ∃ i a b v, i < d ∧ RepPair c a b v ∧ Single c ζ d i a b v := by
  classical
  have hd := C.two
  let S : ℝ → ℝ → ℂ → Finset ℕ := fun a b v => (Finset.range d).filter fun i => PtSide (psiU c) a b v ((fc c)^[i] ζ)
  have hS : ∀ {a b v i}, i ∈ S a b v ↔ i < d ∧ PtSide (psiU c) a b v ((fc c)^[i] ζ) := fun {a b v i} => by simp [S]
  have hex : ∃ m, ∃ a b v, RepPair c a b v ∧ (S a b v).Nonempty ∧ (S a b v).card = m := by
    obtain ⟨a, b, v, R, h, -⟩ := C.sep 0 1 (by rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
    exact ⟨_, a, b, v, R, ⟨0, hS.2 ⟨by omega, h⟩⟩, rfl⟩
  obtain ⟨a, b, v, R, ⟨i, hi⟩, hm⟩ := Nat.find_spec hex
  have hmin := fun m => Nat.find_min (m := m) hex
  obtain ⟨hid, hi⟩ := hS.1 hi
  refine ⟨i, a, b, v, hid, R, hi, fun j hj => ?_⟩
  by_contra hne
  have hB := fun i => C.reg.reg i
  have hj' := C.same _ (j % d) (Nat.mod_modEq j d).symm a b v R hj
  have hne' : ¬ i ≡ j % d [MOD d] := fun h => hne ((h.trans (Nat.mod_modEq j d)).symm)
  obtain ⟨e, f, u, Q, h1, h2⟩ := C.sep _ _ hne'
  obtain ⟨a', b', v', R', hsub, h⟩ := R.split hc Q (hB i) (hB _) hi hj' h1 h2
  have hjd : j % d < d := Nat.mod_lt _ (by omega)
  have hss : ∀ {k k'}, k < d → k' < d → PtSide (psiU c) a b v ((fc c)^[k'] ζ) → PtSide (psiU c) a' b' v' ((fc c)^[k] ζ) →
      ¬ PtSide (psiU c) a' b' v' ((fc c)^[k'] ζ) → False := fun {k k'} hk hk' g0 g1 g2 => by
    refine hmin (S a' b' v').card ?_ ⟨a', b', v', R', ⟨k, hS.2 ⟨hk, g1⟩⟩, rfl⟩
    rw [← hm]
    refine Finset.card_lt_card ⟨fun l hl => ?_, fun hsup => g2 (hS.1 (hsup (hS.2 ⟨hk', g0⟩))).2⟩
    exact hS.2 ⟨(hS.1 hl).1, hsub _ (hS.1 hl).2⟩
  rcases h with ⟨g1, g2⟩ | ⟨g1, g2⟩
  · exact hss hid hjd hj' g1 g2
  · exact hss hjd hid hi g1 g2

/-- **The class of `ζ` is alone on the side of a pair.** -/
theorem exists_single_value : ∃ a b v, RepPair c a b v ∧ Single c ζ d 0 a b v := by
  obtain ⟨i, a, b, v, hi, R, h⟩ := C.exists_single hc
  induction i generalizing a b v with
  | zero => exact ⟨a, b, v, R, h⟩
  | succ i ih =>
    have hcs : ¬ PtSide (psiU c) a b v c := fun h1 => by
      have h2 := h.2 0 ((C.val _ _ _ R).1 h1)
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hi] at h2; omega
    obtain ⟨w, L, hw⟩ := R.lift hc C.reg hcs
    have hlen : b / 2 < a / 2 + 1 / 2 := by linarith [R.len]
    have e : ∀ x, PtSide (psiU c) (2 * (a / 2)) (2 * (b / 2)) (fc c w) x ↔ PtSide (psiU c) a b v x := fun x => by
      rw [hw, show 2 * (a / 2) = a by ring, show 2 * (b / 2) = b by ring]
    have hL : ∀ x, PtSide (psiU c) (a / 2) (b / 2) w x → PtSide (psiU c) a b v (fc c x) := fun x hx => (e _).1 (L.side_map hc hlen hx)
    have hcl : ∀ {j}, PtSide (psiU c) a b v (fc c ((fc c)^[j] ζ)) → j ≡ i [MOD d] := fun {j} hj => by
      rw [← Function.iterate_succ_apply' (fc c)] at hj
      exact Nat.ModEq.add_right_cancel' 1 (h.2 _ hj)
    have h1 := h.1
    rw [Function.iterate_succ_apply', ← e] at h1
    rcases L.side_lift hc hlen h1 with h2 | h2
    · exact ih _ _ _ (by omega) L ⟨h2, fun j hj => hcl (hL _ hj)⟩
    · have h3 := h2.neg (isInvBottcher_psiU hc) hc
      rw [neg_neg] at h3
      refine ih _ _ _ (by omega) (L.neg hc) ⟨h3, fun j hj => hcl ?_⟩
      have h4 := (hj.neg (isInvBottcher_psiU hc) hc).add_int (-1)
      push_cast at h4
      rw [neg_neg, show a / 2 + 1 / 2 + 1 / 2 + -1 = a / 2 by ring, show b / 2 + 1 / 2 + 1 / 2 + -1 = b / 2 by ring] at h4
      have h5 := hL _ h4
      rwa [show fc c (-(fc c)^[j] ζ) = fc c ((fc c)^[j] ζ) by rw [fc_eq, fc_eq, neg_sq]] at h5

/-- A side with the class of `ζ` alone is short. -/
lemma short_of_single (R : RepPair c a b v) (h : Single c ζ d 0 a b v) : b < a + 1 / 2 := by
  have hd := C.two
  obtain ⟨n, hn⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h1 : ¬ PtSide (psiU c) a b v ((fc c)^[n] ζ) := fun h1 => by
    have := h.2 _ h1
    rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at this; omega
  have h2 := (R.side_or hc (C.reg.reg n)).resolve_left h1
  by_contra hlen
  rcases (not_lt.1 hlen).eq_or_lt with e | hlt
  · exact R.iterate_ne_zero hc C.reg 0 (landing_eq_zero_of_half hc R.left (by rw [e]; exact R.right))
  have hlen' : a + 1 < b + 1 / 2 := by linarith
  have h3 := R.opp.side_map hc hlen' h2
  rw [← Function.iterate_succ_apply' (fc c)] at h3
  have R' := R.opp.double hc hlen'
  have h4 := C.same (n + 1) 0 (by rw [Nat.ModEq, ← hn, Nat.mod_self, Nat.zero_mod]) _ _ _ R' h3
  exact not_side_double hc R.len hlen' R.opp.left R.opp.right ((C.val _ _ _ R').2 h4)

/-- **A characteristic pair with the class of `ζ` alone on its side.** -/
theorem exists_outer_charPair : ∃ a b v, RepPair c a b v ∧ Single c ζ d 0 a b v ∧ OffSector a b := by
  obtain ⟨a₀, b₀, u, Q, hQ⟩ := C.exists_single_value hc
  have hQs := C.short_of_single hc Q hQ
  have hcQ := (C.val _ _ _ Q).2 hQ.1
  obtain ⟨k, p, m, m', hp, hm, hm', hr⟩ := Q.rep
  obtain ⟨a, b, v, S, hs, O, hmin⟩ := exists_charPair_min hc hp hm hm' (fun l h => by
      have h1 : (0 : ℝ) < l := by linarith [Q.lt]
      have h2 : (l : ℝ) < 1 := by linarith [Q.len]
      have h1 : 0 < l := by exact_mod_cast h1
      have h2 : l < 1 := by exact_mod_cast h2
      omega) Q.left Q.right (Q.iterate_ne_zero hc C.reg) (Q.iterate_ne_value hc C.reg)
  have hlt := S.lt
  have hln := S.len
  -- the characteristic pair is a repelling pair
  obtain ⟨i, hi⟩ := S.mem
  have hfix := iterate_fixed_of_landing hc hm (Q.left.iterate hc k)
  have hper : ∀ {x : ℝ}, InOrb a₀ b₀ x → ∃ l : ℤ, (2 : ℝ) ^ p * (2 ^ k * x) = 2 ^ k * x + l := by
    rintro x ⟨j, l, rfl | rfl⟩
    · exact ⟨2 ^ j * m + (2 ^ p * 2 ^ k - 2 ^ k) * l, by push_cast; linear_combination (2 : ℝ) ^ j * hm⟩
    · exact ⟨2 ^ j * m' + (2 ^ p * 2 ^ k - 2 ^ k) * l, by push_cast; linear_combination (2 : ℝ) ^ j * hm'⟩
  obtain ⟨l, hl⟩ := hper S.orb₁
  obtain ⟨l', hl'⟩ := hper S.orb₂
  have R : RepPair c a b v := ⟨hlt, by linarith, S.land₁, S.land₂, k, p, l, l', hp, hl, hl', by
    rw [hi, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, deriv_iterate_cycle hp hfix (norm_pos_iff.1 (by linarith))]; exact hr⟩
  have o₁ : InOrb a₀ b₀ a₀ := ⟨0, 0, Or.inl (by simp)⟩
  have o₂ : InOrb a₀ b₀ b₀ := ⟨0, 0, Or.inr (by simp)⟩
  have hQmin := hmin _ (ShortPair.critLen_mem ⟨Q.lt, hQs, o₁, o₂, Q.left, Q.right, 0, rfl⟩ hcQ)
  -- its side is inside the side of the first pair
  have hsub : ∀ z, PtSide (psiU c) a b v z → PtSide (psiU c) a₀ b₀ u z := by
    intro z hz
    obtain ⟨j, h⟩ := pos_cases a₀ b₀ a b
    have R₁ := R.add_int j
    have s₁ := hs.add_int j
    have hQl := Q.lt
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact R₁.mono hc Q h1 h2 (hz.add_int j)
    · linarith
    · exact (Q.not_both hc hcQ (R₁.mono hc Q.opp h1 h2 s₁)).elim
    · have e1 : a + (j + (-1 : ℤ)) = a₀ := by push_cast; linarith
      have e2 : b + (j + (-1 : ℤ)) = b₀ := by push_cast; linarith
      have R₂ := R₁.add_int (-1)
      rw [add_assoc, add_assoc, e1, e2] at R₂
      have h5 := (hz.add_int j).add_int (-1)
      rw [add_assoc, add_assoc, e1, e2] at h5
      exact tendsto_nhds_unique R₂.left Q.left ▸ h5
    · exfalso
      obtain rfl := RepPair.eq_of_linked hc Q R₁ h1 h2 h3 h4
      have lb : Lands c b₀ u := Q.right
      rcases side_split hc h2 h3 R₁.len R₁.left lb R₁.right (critical_value_mem_K hc) s₁ with h | h
      · have := hmin _ (ShortPair.critLen_mem ⟨h2, by linarith, S.orb₁.add_int j, o₂, R₁.left, lb, 0, rfl⟩ h)
        linarith
      · refine Q.not_both hc hcQ (h.mono_of_le hc le_rfl h3 h4.le (by linarith) lb R₁.right lb Q.opp.right)
    · exfalso
      have h5 : Lands c (a₀ + 1) u := Q.opp.right
      have h6 : RepPair c (a₀ + 1) (b₀ + 1) u := by simpa using Q.add_int 1
      have e := RepPair.eq_of_linked hc R₁ h6 (by linarith) (by linarith) (by linarith) (by linarith)
      rw [← e] at h5
      rcases side_split hc h2 (by linarith) R₁.len R₁.left h5 R₁.right (critical_value_mem_K hc) s₁ with h | h
      · exact Q.not_both hc hcQ (h.mono_of_le hc h1.le h2 le_rfl (by linarith) R₁.left h5 (e ▸ Q.opp.left) h5 |> fun h => e ▸ h)
      · have := hmin _ (ShortPair.critLen_mem ⟨by linarith, by linarith, by simpa using o₁.add_int 1, S.orb₂.add_int j, h5, R₁.right, 0, e⟩ h)
        linarith
  exact ⟨a, b, v, R, ⟨(C.val _ _ _ R).1 hs, fun j hj => hQ.2 j (hsub _ hj)⟩, O⟩

end CycleClasses

end

end MLC.Quadratic

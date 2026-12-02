import Mlc.Foundations.FNewWielandt
/-!
# Sharpness of Wielandt's bound: the Wielandt digraph

For `M = m + 2 ≥ 2` the *Wielandt relation* on `Fin M` is the cycle `i → i + 1 (mod M)` together
with the chord `M - 1 → 1`. It is primitive (`isPrimitiveRel_wielandtRel`), and there is no walk of
length `(M - 1)^2` from `0` to `0` (`not_reach_wielandtRel`). So the bound `(M - 1)^2 + 1` of
`wielandt` cannot be lowered (Wielandt 1950; Brualdi–Ryser, *Combinatorial matrix theory*,
Thm 3.5.6).

The proof of the lower bound: a walk from `0` to a vertex `x` of length `n` satisfies
`n = x + M a + (M - 1) b` if `x ≥ 1`, and `n = M a + (M - 1) b` with `a ≥ 1` or `n = 0` if `x = 0`
(the walk goes around the long cycle `a` times through `0` and around the short cycle `b` times).
`(M - 1)^2 = M a + (M - 1) b` with `a ≥ 1` forces `(M - 1) ∣ a`, hence `M a ≥ M (M - 1) > (M-1)^2`.
Primitivity: every length `N ≥ (M - 1)(M - 2)` is a sum of the two cycle lengths `M - 1` and `M`
(Sylvester), and the two cycles meet at the vertex `M - 1`.
-/

namespace MLC.Foundations.New

/-- The Wielandt relation on `Fin (m + 2)`: `i → i + 1 (mod m + 2)` and the chord `m + 1 → 1`. -/
def wielandtRel (m : ℕ) (i j : Fin (m + 2)) : Prop :=
  j.val = (i.val + 1) % (m + 2) ∨ (i.val = m + 1 ∧ j.val = 1)

/-- The walk invariant of the Wielandt relation. -/
private def WInv (m n x : ℕ) : Prop :=
  ∃ a b : ℕ, (1 ≤ x ∧ n = x + (m + 2) * a + (m + 1) * b) ∨
    (x = 0 ∧ n = (m + 2) * a + (m + 1) * b ∧ (1 ≤ a ∨ n = 0))

private theorem wInv_of_reach (m : ℕ) {n : ℕ} {y : Fin (m + 2)}
    (h : Reach (wielandtRel m) n 0 y) : WInv m n y.val := by
  induction n generalizing y with
  | zero =>
    have : y = 0 := (show (0 : Fin (m + 2)) = y from h).symm
    subst this
    exact ⟨0, 0, Or.inr ⟨rfl, by simp, Or.inr rfl⟩⟩
  | succ n ih =>
    obtain ⟨u, hu, huy⟩ := h
    obtain ⟨a, b, hab⟩ := ih hu
    have hlt := u.isLt
    rcases huy with h1 | ⟨h1, h2⟩
    · rcases Nat.lt_or_ge (u.val + 1) (m + 2) with hl | hl
      · rw [Nat.mod_eq_of_lt hl] at h1
        rw [h1]
        rcases hab with ⟨_, he⟩ | ⟨h0, he, -⟩
        · exact ⟨a, b, Or.inl ⟨by omega, by rw [he]; ring⟩⟩
        · exact ⟨a, b, Or.inl ⟨by omega, by rw [he, h0]; ring⟩⟩
      · have hu1 : u.val = m + 1 := by omega
        have hy0 : y.val = 0 := by rw [h1, hu1]; exact Nat.mod_self _
        rw [hy0]
        rcases hab with ⟨_, he⟩ | ⟨h0, -, -⟩
        · exact ⟨a + 1, b, Or.inr ⟨rfl, by rw [he, hu1]; ring, Or.inl (by omega)⟩⟩
        · omega
    · rw [h2]
      rcases hab with ⟨_, he⟩ | ⟨h0, -, -⟩
      · exact ⟨a, b + 1, Or.inl ⟨le_rfl, by rw [he, h1]; ring⟩⟩
      · omega

/-- **No walk of length `(M - 1)^2` from `0` to `0`** in the Wielandt relation, `M = m + 2`. -/
theorem not_reach_wielandtRel (m : ℕ) : ¬ Reach (wielandtRel m) ((m + 1) ^ 2) 0 0 := by
  intro h
  obtain ⟨a, b, hab⟩ := wInv_of_reach m h
  rcases hab with ⟨h0, -⟩ | ⟨-, he, ha⟩
  · simp at h0
  · have ha : 1 ≤ a := by
      rcases ha with ha | ha
      · exact ha
      · exact absurd ha (by positivity)
    have hdvd : (m + 1) ∣ a := by
      have e : (m + 1) ^ 2 = a + (m + 1) * (a + b) := by rw [he]; ring
      have h1 : (m + 1) ∣ a + (m + 1) * (a + b) := e ▸ Dvd.intro (m + 1) (by ring)
      exact (Nat.dvd_add_left (Dvd.intro _ rfl)).1 h1
    have := Nat.le_of_dvd (by omega) hdvd
    nlinarith

/-- The long cycle `j ↦ j mod (m + 2)`. -/
private def cyc (m j : ℕ) : Fin (m + 2) := ⟨j % (m + 2), Nat.mod_lt _ (by omega)⟩

private theorem cyc_step (m j : ℕ) : wielandtRel m (cyc m j) (cyc m (j + 1)) := by
  left
  simp only [cyc]
  rw [Nat.add_mod j 1, Nat.add_mod (j % (m + 2)) 1, Nat.mod_mod]

private theorem cyc_val (m : ℕ) (x : Fin (m + 2)) : cyc m x.val = x :=
  Fin.ext (by simp [cyc, Nat.mod_eq_of_lt x.isLt])

private theorem cyc_add (m j : ℕ) : cyc m (j + (m + 2)) = cyc m j :=
  Fin.ext (by simp [cyc])

private theorem reach_mul {R : Fin (m + 2) → Fin (m + 2) → Prop} {L : ℕ} {v : Fin (m + 2)}
    (h : Reach R L v v) (p : ℕ) : Reach R (L * p) v v := by
  induction p with
  | zero => simp
  | succ p ih => rw [Nat.mul_succ]; exact ih.trans h

/-- Sylvester: every `N ≥ m (m + 1)` is `(m + 1) p + (m + 2) q`. -/
private theorem sylvester (m N : ℕ) (hN : m * (m + 1) ≤ N) :
    ∃ p q, N = (m + 1) * p + (m + 2) * q := by
  have h1 := Nat.div_add_mod N (m + 1)
  have h2 := Nat.mod_lt N (show 0 < m + 1 by omega)
  have h3 : m ≤ N / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  refine ⟨N / (m + 1) - N % (m + 1), N % (m + 1), ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, N / (m + 1) = N % (m + 1) + d := ⟨N / (m + 1) - N % (m + 1), by omega⟩
  rw [hd, Nat.add_sub_cancel_left]
  rw [hd] at h1
  linarith

/-- **The Wielandt relation is primitive.** -/
theorem isPrimitiveRel_wielandtRel (m : ℕ) : IsPrimitiveRel (wielandtRel m) := by
  set top : Fin (m + 2) := cyc m (m + 1)
  have long : Reach (wielandtRel m) (m + 2) top top := by
    have := reach_of_seq (cyc m) (cyc_step m) (m + 1) (m + 2)
    rwa [cyc_add] at this
  have short : Reach (wielandtRel m) (m + 1) top top := by
    have h1 : wielandtRel m top (cyc m 1) := Or.inr ⟨by simp [top, cyc], by simp [cyc]⟩
    have h2 := reach_of_seq (cyc m) (cyc_step m) 1 m
    have := (reach_one.2 h1).trans h2
    rwa [show 1 + m = m + 1 by ring] at this
  refine ⟨4 * (m + 2) ^ 2, by positivity, fun x y => ?_⟩
  have hx := x.isLt
  have hy := y.isLt
  -- from `x` to `top`
  have d1 : Reach (wielandtRel m) (m + 1 - x.val) x top := by
    have := reach_of_seq (cyc m) (cyc_step m) x.val (m + 1 - x.val)
    rwa [cyc_val, show x.val + (m + 1 - x.val) = m + 1 by omega] at this
  -- from `top` to `y`
  have d2 : Reach (wielandtRel m) (y.val + 1) top y := by
    have := reach_of_seq (cyc m) (cyc_step m) (m + 1) (y.val + 1)
    rwa [show m + 1 + (y.val + 1) = y.val + (m + 2) by ring, cyc_add, cyc_val] at this
  set X := 4 * (m + 2) ^ 2 with hX
  set A := m + 1 - x.val with hA
  set B := y.val + 1 with hB
  have hA' : A ≤ m + 1 := Nat.sub_le _ _
  have hB' : B ≤ m + 2 := by omega
  have hbig : m * (m + 1) + B + A ≤ X := by rw [hX]; nlinarith
  have hAB : A + B ≤ X := le_trans (by rw [Nat.add_assoc, Nat.add_comm B A]; exact Nat.le_add_left _ _) hbig
  obtain ⟨p, q, hpq⟩ := sylvester m (X - A - B) (Nat.le_sub_of_add_le (Nat.le_sub_of_add_le hbig))
  have mid : Reach (wielandtRel m) ((m + 1) * p + (m + 2) * q) top top :=
    (reach_mul short p).trans (reach_mul long q)
  have := (d1.trans mid).trans d2
  clear_value X A B
  rwa [← hpq, show A + (X - A - B) + B = X by omega] at this

/-- **Wielandt's bound is sharp**: on `M = m + 2` points there is a primitive relation with no
walk of length `(M - 1)^2` between some pair of points. -/
theorem wielandt_sharp (m : ℕ) :
    ∃ R : Fin (m + 2) → Fin (m + 2) → Prop, IsPrimitiveRel R ∧ ¬ Reach R ((m + 1) ^ 2) 0 0 :=
  ⟨wielandtRel m, isPrimitiveRel_wielandtRel m, not_reach_wielandtRel m⟩

end MLC.Foundations.New

import Mlc.Foundations.FDynPuzzleChild

/-!
# The rule of the tableau of the critical orbit

Write `R j d` for `z_j ∈ P_d(0)`, with `z_j = f^j(0)` the critical orbit. The *semi-critical depth*
of the column `j` is the largest `d` with `R j d`; the column is critical above it and off-critical
below it, since the pieces are nested. The pieces `P_s(0)` are carried by `f^t` onto
`P_{s-t}(z_t)` (for `t ≤ s`), so that a point `z_i` of `P_s(0)` is carried to `z_{i+t} ∈ P_{s-t}(z_t)`.
Comparing the pieces containing `z_{i+t}` gives the one rule from which Branner and Hubbard's tableau
rules follow:
`R i s → t ≤ s → (R (i+t) (s-t) ↔ R t (s-t))`
(`puzzle_tableau_rule`): inside the shadow of a return, the columns copy the columns of the
beginning of the tableau.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- **`f^t` maps a piece of depth `s ≥ t` onto a piece of depth `s - t`.** -/
lemma image_piece_iterate_le {s t : ℕ} (hts : t ≤ s) {x : ℂ} (hx : x ∈ B.domain s) :
    (fc c)^[t] '' B.piece s x = B.piece (s - t) ((fc c)^[t] x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hts' : t ≤ s := Nat.le_of_succ_le hts
    have hdom : (fc c)^[t] x ∈ B.domain (s - t) :=
      PuzzleBase.iterate_mem_domain (a := s - t) (i := t) (by
        rwa [show s - t + t = s by omega])
    have hdom' : (fc c)^[t] x ∈ B.domain ((s - (t + 1)) + 1) := by
      rwa [show s - (t + 1) + 1 = s - t by omega]
    rw [Function.iterate_succ', Set.image_comp, ih hts' ]
    have := B.image_piece_succ (n := s - (t + 1)) hdom'
    rw [show s - (t + 1) + 1 = s - t by omega] at this
    rw [this]
    simp [Function.comp]

end PuzzleBase

/-- **The rule of the tableau of the critical orbit** (stage S5). Let `z_i = f^i(0)` lie in
`P_s(0)` and `t ≤ s`. Then `z_{i+t}` lies in `P_{s-t}(0)` exactly when `z_t` does: both pieces
`P_{s-t}(z_t)` and `P_{s-t}(0)` contain `z_{i+t}` or neither does. This is the second and third
tableau rule of Branner–Hubbard and Yoccoz in one statement; in terms of the reach
`ρ(i) = i + (number of depths d with z_i ∈ P_d(0)) - 1` it reads
`min(ρ(i+t), ρ(i)) = min(ρ(t) + i, ρ(i))`. -/
theorem puzzle_tableau_rule {c : ℂ} (B : PuzzleBase c) {i t s : ℕ} (hts : t ≤ s)
    (hi : (fc c)^[i] 0 ∈ B.piece s 0) :
    (fc c)^[i + t] 0 ∈ B.piece (s - t) 0 ↔ (fc c)^[t] 0 ∈ B.piece (s - t) 0 := by
  have h0 : (0 : ℂ) ∈ B.domain s := B.mem_domain_of_mem_piece hi
  have himg : (fc c)^[i + t] 0 ∈ B.piece (s - t) ((fc c)^[t] 0) := by
    rw [← B.image_piece_iterate_le hts h0]
    refine ⟨(fc c)^[i] 0, hi, ?_⟩
    rw [add_comm, Function.iterate_add_apply]
  have hzt : (fc c)^[t] 0 ∈ B.domain (s - t) := B.mem_domain_of_mem_piece himg
  constructor
  · intro hw
    have e1 := B.piece_eq_of_mem hw
    have e2 := B.piece_eq_of_mem himg
    rw [e2] at e1
    rw [← e1]
    exact B.mem_piece_self hzt
  · intro hz
    have e1 := B.piece_eq_of_mem hz
    rw [← e1]
    exact himg

/-- **The preimage property of a child, for any puzzle** in which `f` is injective on the pieces that do not lie over the critical value. See
`puzzle_child_preimage`. -/
theorem PuzzleBase.child_preimage {c : ℂ} (B : PuzzleBase c)
    (hB : ∀ n x, x ∈ B.domain (n + 1) → c ∉ B.piece n (fc c x) → Set.InjOn (fc c) (B.piece (n + 1) x)) {p M : ℕ}
    (hret : (fc c)^[M + 1] 0 ∈ B.piece (p + 1) 0)
    (huni : ∀ i, 0 < i → i ≤ M → (fc c)^[i] 0 ∉ B.piece (p + M + 1 - i) 0)
    {w : ℂ} (hw : w ∈ B.piece (p + M + 1) 0) (hwN : (fc c)^[M + 1] w ∈ B.piece (p + 1) 0) :
    w ∈ B.piece (p + M + 2) 0 := by
  have hf0 : fc c 0 = c := by simp [fc]
  have hz : ∀ a, (fc c)^[a] c = (fc c)^[a + 1] 0 := fun a => by
    rw [Function.iterate_succ_apply, hf0]
  -- the domains
  have hdom_iff : ∀ a i (y : ℂ), y ∈ B.domain (a + i) ↔ (fc c)^[i] y ∈ B.domain a := by
    intro a i y
    simp only [PuzzleBase.domain, Set.mem_preimage]
    rw [Function.iterate_add_apply]
  have h0N : (0 : ℂ) ∈ B.domain (p + M + 2) := by
    have : (fc c)^[M + 1] 0 ∈ B.domain (p + 1) := B.piece_subset_domain _ _ hret
    have := (hdom_iff (p + 1) (M + 1) 0).2 this
    rwa [show p + 1 + (M + 1) = p + M + 2 by omega] at this
  have hcdom : c ∈ B.domain (p + M + 1) := by
    have : (0 : ℂ) ∈ B.domain (p + M + 1 + 1) := h0N
    rw [PuzzleBase.domain_succ] at this
    simpa [hf0] using this
  have h0' : (0 : ℂ) ∈ B.domain (p + M + 1) := B.mem_domain_of_mem_piece hw
  -- injectivity of the iterates of `f` on `P_{p+M}(c)`
  have hinj : ∀ a, a ≤ M → Set.InjOn (fc c)^[a] (B.piece (p + M) c) := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      have hcdom' : c ∈ B.domain (p + M) := B.domain_succ_subset _ hcdom
      have himg : (fc c)^[a] '' B.piece (p + M) c = B.piece (p + M - a) ((fc c)^[a] c) :=
        B.image_piece_iterate_le (by omega) hcdom'
      have hxmem : (fc c)^[a] c ∈ B.piece (p + M - a) ((fc c)^[a] c) :=
        himg ▸ ⟨c, B.mem_piece_self hcdom', rfl⟩
      have hxdom : (fc c)^[a] c ∈ B.domain (p + M - a - 1 + 1) := by
        rw [show p + M - a - 1 + 1 = p + M - a by omega]
        exact B.mem_domain_of_mem_piece hxmem
      have hcrit : c ∉ B.piece (p + M - a - 1) (fc c ((fc c)^[a] c)) := by
        intro hcr
        have := (B.critical_value_mem_piece_iff).1 hcr
        rw [show p + M - a - 1 + 1 = p + M + 1 - (a + 1) by omega, hz a] at this
        exact huni (a + 1) (by omega) ha this
      have hstep := hB (p + M - a - 1) _ hxdom hcrit
      rw [show p + M - a - 1 + 1 = p + M - a by omega] at hstep
      rw [Function.iterate_succ']
      refine Set.InjOn.comp (t := B.piece (p + M - a) ((fc c)^[a] c)) hstep (ih (by omega)) ?_
      intro z hz'
      rw [← himg]
      exact ⟨z, hz', rfl⟩
  -- the image of `w`
  have hv : fc c w ∈ B.piece (p + M) c := by
    have := B.image_piece_succ (n := p + M) h0'
    rw [hf0] at this
    rw [← this]
    exact ⟨w, hw, rfl⟩
  have hcdom' : c ∈ B.domain (p + M) := B.domain_succ_subset _ hcdom
  -- surjectivity of `f^M` from `P_{p+M+1}(c)` onto `P_{p+1}(z_{M+1})`
  have hsurj : (fc c)^[M] '' B.piece (p + M + 1) c = B.piece (p + 1) ((fc c)^[M + 1] 0) := by
    have := B.image_piece_iterate_le (s := p + M + 1) (t := M) (by omega) hcdom
    rw [show p + M + 1 - M = p + 1 by omega, hz M] at this
    exact this
  have hP : B.piece (p + 1) ((fc c)^[M + 1] 0) = B.piece (p + 1) 0 := B.piece_eq_of_mem hret
  have hwN' : (fc c)^[M] (fc c w) ∈ B.piece (p + 1) ((fc c)^[M + 1] 0) := by
    rw [hP, ← Function.iterate_succ_apply]
    exact hwN
  rw [← hsurj] at hwN'
  obtain ⟨u, hu, hue⟩ := hwN'
  have hu' : u ∈ B.piece (p + M) c := B.piece_succ_subset hcdom hu
  have huv : u = fc c w := hinj M le_rfl hu' hv hue
  have hfw : fc c w ∈ B.piece (p + M + 1) c := huv ▸ hu
  have hcw : c ∈ B.piece (p + M + 1) (fc c w) := B.mem_piece_comm.1 hfw
  exact B.critical_value_mem_piece_iff.1 hcw

/-- **The preimage property of a child: the unramified double cover** (stage S5, conditional route).
Over a ray datum `d`: let the critical orbit be back in `P_{p+1}(0)` at time `M + 1`, and let it
stay out of `P_{p+M+1-i}(0)` at the times `0 < i ≤ M` in between (the diagonal of the child
`A_{p+M+1}(0)` of `A_p(0)` meets no critical or semi-critical annulus). Then a point `w` of
`P_{p+M+1}(0)` that `f^{M+1}` carries into `P_{p+1}(0)` already lies in `P_{p+M+2}(0)`: the whole
preimage of `P_{p+1}(0)` in `P_{p+M+1}(0)` is the critical piece `P_{p+M+2}(0)`. Hence a semi-critical
column at depth `p+M+1` is carried to a semi-critical column at depth `p` (the third tableau rule). -/
theorem puzzle_child_preimage {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {p M : ℕ}
    (hret : (fc c)^[M + 1] 0 ∈ (d.toBase h hρ).piece (p + 1) 0)
    (huni : ∀ i, 0 < i → i ≤ M → (fc c)^[i] 0 ∉ (d.toBase h hρ).piece (p + M + 1 - i) 0)
    {w : ℂ} (hw : w ∈ (d.toBase h hρ).piece (p + M + 1) 0)
    (hwN : (fc c)^[M + 1] w ∈ (d.toBase h hρ).piece (p + 1) 0) :
    w ∈ (d.toBase h hρ).piece (p + M + 2) 0 :=
  (d.toBase h hρ).child_preimage (fun n _ hx hcr => puzzle_piece_injOn h hc d hρ n hx hcr) hret huni hw hwN

end

end MLC.Quadratic

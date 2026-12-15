import Mlc.Foundations.FDynPuzzleTrapped
import Mlc.Foundations.FDynPuzzleNested

/-!
# The pacman: the first return to the critical piece

Over a ray datum `d`, the puzzle pieces `P_n(x)` around the critical point `0` form the critical
nest. When the critical orbit returns to the critical piece `P_m(0)`, the first return map is
`f^k : P_{m+k}(0) → P_m(0)`. If the closure of the domain lies inside the range it is a
quadratic-like map (a genuine ring). If the closure of the domain touches the boundary of the range,
which happens along the rays at `α`, it is a *pacman*: a degree-`2` proper map whose domain is
pinched against its range. This is the object of the satellite case, Problem 4.3.

* `PuzzleBase.IsPacman m k`: `k` is the first return time of the critical orbit to `P_m(0)`
  (and `0` lies in the depth-`m + k` domain).
* `PuzzleBase.piece_mono`: pieces of larger depth around one point are nested.
* `IsPacman.dom_subset`, `IsPacman.image`: `P_{m+k}(0) ⊆ P_m(0)` and `f^k` maps it onto `P_m(0)`.
* `pacman_double_cover`: the first return is a **double cover**: `P_{m+k+1}(0) = f⁻¹(P_{m+k}(c))` is
  the whole preimage of the piece through the critical value, and `f^k` is injective on that piece
  and maps it onto `P_m(0)`; so `f^{k+1} = f^k ∘ f` is `f` (degree `2`) followed by a conformal
  isomorphism.
* `PuzzleBase.Genuine`: the closure of the domain lies in the range (the quadratic-like case).
  `PuzzleBase.pinch_mem_Γ`: a point of the closure of the domain that is not in the range is
  mapped by `f^m` into the rays `Γ`.
* `exists_isPacman_of_return`: a critical orbit that returns to `P_m(0)` has a first return.
* `pacman_ring_modulus`: the ring of depth `n + 1` around the return value `f^{k+1}(0)` has at most twice the
  modulus of the ring of depth `n + k + 2` around `0`, given genuine rings at depths `n + k + 1`, `n + k + 2`;
  `pacman_ring_modulus_recurrent`: if the return value lies in `P_{n+2}(0)`, the ring `k + 1` levels deeper
  has at least half the modulus of the ring of depth `n + 1` around `0`.

By hand: for a satellite renormalization the pinch point is the fixed point `α`, the return map is
the pacman of Milnor and of the pacman renormalization of Lyubich, and the a priori bounds of Problem
4.3 are bounds on the moduli of the annuli around it, uniform in the relative period. None of that
is proved here; the file only fixes the object.
-/

open Complex Filter Topology Set
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- Pieces of larger depth around one point are nested. -/
lemma piece_mono {m d : ℕ} {x : ℂ} (hx : x ∈ B.domain (m + d)) : B.piece (m + d) x ⊆ B.piece m x := by
  induction d with
  | zero => exact fun _ hz => hz
  | succ d ih =>
    have hx' : x ∈ B.domain (m + d) := B.domain_succ_subset _ hx
    exact (B.piece_succ_subset hx).trans (ih hx')

lemma domain_mono {m d : ℕ} {x : ℂ} (hx : x ∈ B.domain (m + d)) : x ∈ B.domain m := by
  induction d with
  | zero => exact hx
  | succ d ih => exact ih (B.domain_succ_subset _ hx)

/-- **The first return of the critical orbit to the critical piece of depth `m`**: `k` is the least
positive time at which `f^k 0` lies in `P_m(0)`, and `0` lies in the depth-`m + k` domain, so that
`f^k : P_{m+k}(0) → P_m(0)` is defined. -/
structure IsPacman (m k : ℕ) : Prop where
  pos : 0 < k
  mem : (0 : ℂ) ∈ B.domain (m + k)
  returns : (fc c)^[k] 0 ∈ B.piece m 0
  first : ∀ j, 0 < j → j < k → (fc c)^[j] 0 ∉ B.piece m 0

/-- The first return is **genuine** (quadratic-like): the closure of the domain `P_{m+k}(0)` lies in
the range `P_m(0)`. -/
def Genuine (m k : ℕ) : Prop := closure (B.piece (m + k) 0) ⊆ B.piece m 0

variable {B} {m k : ℕ}

lemma IsPacman.dom_subset (hP : B.IsPacman m k) : B.piece (m + k) 0 ⊆ B.piece m 0 :=
  B.piece_mono hP.mem

/-- `f^k` maps the domain of the return onto the critical piece `P_m(0)`. -/
lemma IsPacman.image (hP : B.IsPacman m k) :
    (fc c)^[k] '' B.piece (m + k) 0 = B.piece m 0 := by
  rw [B.image_piece_iterate_le (by omega) hP.mem, Nat.add_sub_cancel]
  exact B.piece_eq_of_mem hP.returns

/-- The pieces `f^j(P_{m+k}(0))`, `0 < j < k`, do not contain the critical point. -/
lemma IsPacman.zero_not_mem (hP : B.IsPacman m k) {j : ℕ} (hj : 0 < j) (hjk : j < k) :
    (0 : ℂ) ∉ B.piece (m + k - j) ((fc c)^[j] 0) := by
  intro h0
  have hx0 : (0 : ℂ) ∈ B.domain (m + k - j) := B.domain_mono (m := m + k - j) (d := j)
    (by rw [Nat.sub_add_cancel (by omega)]; exact hP.mem)
  have hxj : (fc c)^[j] 0 ∈ B.domain (m + k - j) := by
    have : (fc c)^[m + k - j] ((fc c)^[j] 0) ∈ B.base0 := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      exact hP.mem
    exact this
  have heq : B.piece (m + k - j) 0 = B.piece (m + k - j) ((fc c)^[j] 0) :=
    B.piece_eq_of_mem h0
  have hmem : (fc c)^[j] 0 ∈ B.piece (m + k - j) 0 := by
    rw [heq]; exact B.mem_piece_self hxj
  have hsub : B.piece (m + k - j) 0 ⊆ B.piece m 0 := by
    have hd : (0 : ℂ) ∈ B.domain (m + (k - j)) := by
      rw [show m + (k - j) = m + k - j by omega]; exact hx0
    have := B.piece_mono (m := m) (d := k - j) hd
    rwa [show m + (k - j) = m + k - j by omega] at this
  exact hP.first j hj hjk (hsub hmem)

end PuzzleBase

/-- **`f^N` is injective on a piece of depth `m + N`, onto the piece of depth `m`**, when the pieces
along the orbit do not contain the critical point. -/
theorem puzzle_iterate_injOn_shifted {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∀ (N : ℕ) (x : ℂ), x ∈ (d.toBase h hρ).domain (m + N) →
      (∀ i < N, (0 : ℂ) ∉ (d.toBase h hρ).piece (m + N - i) ((fc c)^[i] x)) →
      Set.InjOn ((fc c)^[N]) ((d.toBase h hρ).piece (m + N) x) ∧
        (fc c)^[N] '' (d.toBase h hρ).piece (m + N) x =
          (d.toBase h hρ).piece m ((fc c)^[N] x) := by
  intro N
  induction N with
  | zero =>
    intro x hx _
    refine ⟨fun z₁ _ z₂ _ he => by simpa using he, ?_⟩
    simp
  | succ N ih =>
    intro x hx hnot
    set B := d.toBase h hρ with hB
    have hx1 : x ∈ B.domain (m + N + 1) := hx
    have hfx : fc c x ∈ B.domain (m + N) := by rw [PuzzleBase.domain_succ] at hx1; exact hx1
    refine ⟨?_, B.image_piece_iterate_le (by omega) hx |>.trans (by rw [Nat.add_sub_cancel])⟩
    have h0 : (0 : ℂ) ∉ B.piece (m + N + 1) x := by
      have := hnot 0 (by omega)
      exact this
    have hcnot : c ∉ B.piece (m + N) (fc c x) := fun hcm => h0
      ((puzzle_critical_piece h d hρ (m + N) hx1 hcm).1)
    have hnot' : ∀ i < N, (0 : ℂ) ∉ B.piece (m + N - i) ((fc c)^[i] (fc c x)) := by
      intro i hi
      have := hnot (i + 1) (by omega)
      rw [show m + (N + 1) - (i + 1) = m + N - i by omega, Function.iterate_succ_apply] at this
      exact this
    obtain ⟨hinj, -⟩ := ih (fc c x) hfx hnot'
    have hf := puzzle_piece_injOn h hc d hρ (m + N) hx1 hcnot
    have hmem : ∀ z ∈ B.piece (m + N + 1) x, fc c z ∈ B.piece (m + N) (fc c x) :=
      fun z hz => by rw [← B.image_piece_succ hx1]; exact ⟨z, hz, rfl⟩
    intro z₁ hz₁ z₂ hz₂ he
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at he
    exact hf hz₁ hz₂ (hinj (hmem z₁ hz₁) (hmem z₂ hz₂) he)

/-- **The first return to the critical piece is a double cover followed by a conformal
isomorphism** (stage S3/S4). Over a ray datum, if `k + 1` is the first return time of the critical
orbit to `P_m(0)`, then `P_{m+k+1}(0)` is the whole preimage of the piece `P_{m+k}(c)` through the
critical value (so `f` maps it onto `P_{m+k}(c)` as a proper map of degree `2`), `f^k` is injective
on `P_{m+k}(c)` and maps it onto `P_m(0)`, and `f^{k+1}` maps `P_{m+k+1}(0)` onto `P_m(0)`. -/
theorem pacman_double_cover {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {m k : ℕ} (hP : (d.toBase h hρ).IsPacman m (k + 1)) :
    (0 : ℂ) ∈ (d.toBase h hρ).piece (m + k + 1) 0 ∧
      (d.toBase h hρ).piece (m + k + 1) 0 = fc c ⁻¹' (d.toBase h hρ).piece (m + k) c ∧
      c ∈ (d.toBase h hρ).piece (m + k) c ∧
      Set.InjOn ((fc c)^[k]) ((d.toBase h hρ).piece (m + k) c) ∧
      (fc c)^[k] '' (d.toBase h hρ).piece (m + k) c = (d.toBase h hρ).piece m 0 ∧
      (fc c)^[k + 1] '' (d.toBase h hρ).piece (m + k + 1) 0 = (d.toBase h hρ).piece m 0 := by
  set B := d.toBase h hρ with hB
  have hx1 : (0 : ℂ) ∈ B.domain (m + k + 1) := hP.mem
  have hf0 : fc c 0 = c := by simp [fc]
  have hc' : fc c 0 ∈ B.domain (m + k) := by rw [PuzzleBase.domain_succ] at hx1; exact hx1
  rw [hf0] at hc'
  have hcrit : c ∈ B.piece (m + k) (fc c 0) := by rw [hf0]; exact B.mem_piece_self hc'
  obtain ⟨h1, h2⟩ := puzzle_critical_piece h d hρ (m + k) hx1 hcrit
  rw [hf0] at h2
  have hnot : ∀ i < k, (0 : ℂ) ∉ B.piece (m + k - i) ((fc c)^[i] c) := by
    intro i hi
    have := hP.zero_not_mem (j := i + 1) (by omega) (by omega)
    rw [show m + (k + 1) - (i + 1) = m + k - i by omega, Function.iterate_succ_apply] at this
    rw [hf0] at this
    exact this
  obtain ⟨hinj, himg⟩ := puzzle_iterate_injOn_shifted h hc d hρ m k c hc' hnot
  refine ⟨h1, h2, B.mem_piece_self hc', hinj, ?_, hP.image⟩
  rw [himg]
  have : (fc c)^[k] c = (fc c)^[k + 1] 0 := by
    rw [Function.iterate_succ_apply, hf0]
  rw [this]
  exact B.piece_eq_of_mem hP.returns

namespace PuzzleBase

variable {c : ℂ} {B : PuzzleBase c} {m k : ℕ}

/-- A genuine nested ring of depth `m` gives a genuine first return. -/
lemma genuine_of_nestedAt (hN : B.NestedAt m 0) (hk : 0 < k) (hx : (0 : ℂ) ∈ B.domain (m + k)) :
    B.Genuine m k := by
  have hd : (0 : ℂ) ∈ B.domain (m + 1 + (k - 1)) := by
    rw [show m + 1 + (k - 1) = m + k by omega]; exact hx
  have h1 : B.piece (m + k) 0 ⊆ B.piece (m + 1) 0 := by
    have := B.piece_mono (m := m + 1) (d := k - 1) hd
    rwa [show m + 1 + (k - 1) = m + k by omega] at this
  exact (closure_mono h1).trans hN

/-- **The pinch lies on the rays**: a point of the closure of the domain `P_{m+k}(0)` that is not in
the range `P_m(0)` is mapped by `f^m` into `Γ`. So a first return that is not genuine touches the
rays, as the pacman of a satellite renormalization touches them at `α`. -/
theorem pinch_mem_Γ (hk : 0 < k) (hx : (0 : ℂ) ∈ B.domain (m + k)) {z : ℂ}
    (hz : z ∈ closure (B.piece (m + k) 0)) (hzU : z ∉ B.piece m 0) : (fc c)^[m] z ∈ B.Γ := by
  have hsub : B.piece (m + k) 0 ⊆ B.piece m 0 := B.piece_mono hx
  have hfr : z ∈ frontier (B.piece m 0) := by
    rw [(B.isOpen_piece m 0).frontier_eq]
    exact ⟨closure_mono hsub hz, hzU⟩
  have h1 : z ∈ frontier (B.domain m) :=
    PuzzleBase.frontier_connectedComponentIn_subset (B.isOpen_domain m) 0 hfr
  have h2 : (fc c)^[m] z ∈ frontier B.base0 :=
    (continuous_iterate_fc c m).frontier_preimage_subset _ h1
  rcases B.frontier_base0_subset h2 with h3 | h3
  · exfalso
    have hG : green_function c z ≤ B.ρ / 2 ^ (m + k) := by
      have hsubG : B.piece (m + k) 0 ⊆ {w | green_function c w ≤ B.ρ / 2 ^ (m + k)} :=
        fun w hw => (B.green_lt_of_mem_domain (B.piece_subset_domain _ _ hw)).le
      exact (isClosed_le (continuous_green_function c) continuous_const).closure_subset_iff.2
        hsubG hz
    have h3' : green_function c ((fc c)^[m] z) = B.ρ := h3
    rw [PuzzleBase.green_iterate] at h3'
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    have h2k : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    have : (2 : ℝ) ^ m * green_function c z ≤ B.ρ / 2 ^ k := by
      calc (2 : ℝ) ^ m * green_function c z ≤ 2 ^ m * (B.ρ / 2 ^ (m + k)) :=
            mul_le_mul_of_nonneg_left hG h2m.le
        _ = B.ρ / 2 ^ k := by rw [pow_add]; field_simp
    have : B.ρ / 2 ^ k ≤ B.ρ / 2 :=
      div_le_div_of_nonneg_left B.ρ_pos.le (by norm_num) h2k
    linarith [B.ρ_pos]
  · exact h3

end PuzzleBase

/-- **A critical orbit that returns to `P_m(0)` has a first return** (the least positive return
time). -/
theorem exists_isPacman_of_return {c : ℂ} (B : PuzzleBase c) (h0 : (0 : ℂ) ∈ K c)
    (hΓ : ∀ n, (fc c)^[n] 0 ∉ B.Γ) {m : ℕ}
    (hret : ∃ k, 0 < k ∧ (fc c)^[k] 0 ∈ B.piece m 0) : ∃ k, B.IsPacman m k := by
  classical
  refine ⟨Nat.find hret, ?_⟩
  obtain ⟨hpos, hmem⟩ := Nat.find_spec hret
  exact ⟨hpos, B.mem_domain_of_mem_K h0 (hΓ _), hmem, fun j hj hjk hjm =>
    Nat.find_min hret hjk ⟨hj, hjm⟩⟩

/-! ## The modulus of the rings around the return -/

/-- A point whose depth-`n` piece contains `0` lies in the depth-`n` domain. -/
lemma PuzzleBase.mem_domain_of_zero_mem_piece {c : ℂ} {B : PuzzleBase c} {n : ℕ} {x : ℂ}
    (h0 : (0 : ℂ) ∈ B.piece n x) : x ∈ B.domain n := by
  by_contra hx
  have : B.piece n x = ∅ := connectedComponentIn_eq_empty hx
  rw [this] at h0
  exact h0

/-- Along a first return the intermediate critical pieces are never at depth `≥ m` around an
orbit point: for `0 < i ≤ k`, `0 ∉ P_{n+(k-i)+1}(f^i 0)` as soon as `m ≤ n`. -/
lemma PuzzleBase.IsPacman.zero_not_mem_deep {c : ℂ} {B : PuzzleBase c} {m k : ℕ}
    (hP : B.IsPacman m (k + 1)) {n : ℕ} (hmn : m ≤ n) {i : ℕ} (hi : 0 < i) (hik : i ≤ k) :
    (0 : ℂ) ∉ B.piece (n + (k - i) + 1) ((fc c)^[i] 0) := by
  intro h0
  have hx := PuzzleBase.mem_domain_of_zero_mem_piece h0
  have hd : (fc c)^[i] 0 ∈ B.domain (m + (k + 1) - i + (n - m)) := by
    rwa [show m + (k + 1) - i + (n - m) = n + (k - i) + 1 by omega]
  have hsub := B.piece_mono (m := m + (k + 1) - i) (d := n - m) hd
  rw [show m + (k + 1) - i + (n - m) = n + (k - i) + 1 by omega] at hsub
  exact hP.zero_not_mem hi (by omega) (hsub h0)

/-- **The steps of the critical orbit along a first return**: one critical step (the first) and
`k` univalent steps. -/
lemma pacman_orbitSteps {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {m k n : ℕ} (hP : (d.toBase h hρ).IsPacman m (k + 1))
    (hmn : m ≤ n) (hy : (0 : ℂ) ∈ (d.toBase h hρ).domain (n + k + 3)) :
    OrbitSteps h d hρ n (k + 1) 0 {0} := by
  set B := d.toBase h hρ with hB
  have hf0 : fc c 0 = c := by simp [fc]
  refine ⟨?_, ?_⟩
  · intro i k' hik hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have hk' : k' = k := by omega
    subst hk'
    have hfy : fc c 0 ∈ B.domain (n + k' + 1 + 1) := by
      have : (0 : ℂ) ∈ B.domain (n + k' + 1 + 1 + 1) :=
        B.mem_domain_of_le (by omega) hy
      rw [PuzzleBase.domain_succ] at this; exact this
    rw [Function.iterate_zero_apply, hf0]
    rw [hf0] at hfy
    exact B.mem_piece_self hfy
  · intro i k' hik hi hcm
    have hi0 : i ≠ 0 := by simpa using hi
    have hx : (fc c)^[i] 0 ∈ B.domain (n + k' + 1) := by
      have h1 : (0 : ℂ) ∈ B.domain (n + k' + 1 + i) :=
        B.mem_domain_of_le (by omega) hy
      exact PuzzleBase.iterate_mem_domain h1
    have h0 := (puzzle_critical_piece h d hρ (n + k') hx hcm).1
    have hk'' : k' = k - i := by omega
    exact hP.zero_not_mem_deep hmn (Nat.pos_of_ne_zero hi0) (by omega)
      (by rw [← hk'']; exact h0)

/-- **The modulus of the rings around the return** (stage S4, Problem 4.3). Over a ray datum, let
`k + 1` be the first return time of the critical orbit to `P_m(0)`, `m ≤ n`, and let the rings of
depths `n + k + 1` and `n + k + 2` around `0` be genuine annuli. Then the ring of depth `n + 1`
around the return value `v = f^{k+1}(0)` has at most twice the modulus of the ring of depth
`n + k + 2` around the critical point: the first return is the double cover `f` followed by the
conformal isomorphism `f^k`, and only the double cover costs a factor `2`. -/
theorem pacman_ring_modulus {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {m k n : ℕ} (hP : (d.toBase h hρ).IsPacman m (k + 1))
    (hmn : m ≤ n) (hy : (0 : ℂ) ∈ (d.toBase h hρ).domain (n + k + 3))
    (hn0 : (d.toBase h hρ).NestedAt (n + k + 1) 0) (hn1 : (d.toBase h hρ).NestedAt (n + k + 2) 0) :
    (d.toBase h hρ).ringMod (n + 1) ((fc c)^[k + 1] 0) ≤
      2 * (d.toBase h hρ).ringMod (n + k + 2) 0 := by
  set B := d.toBase h hρ with hB
  have hO := pacman_orbitSteps h d hρ hP hmn hy
  have hy2 : (0 : ℂ) ∈ B.domain (n + (k + 1) + 2) := by
    rw [show n + (k + 1) + 2 = n + k + 3 by omega]; exact hy
  have := puzzle_ring_modulus_orbit_nested h hc d hρ (n := n) (N := k + 1) (y := 0) hy2
    (C := {0}) (by simp) hO (by rw [show n + (k + 1) = n + k + 1 by omega]; exact hn0)
    (by rw [show n + (k + 1) + 1 = n + k + 2 by omega]; exact hn1)
  simpa [show n + (k + 1) + 1 = n + k + 2 by omega] using this

/-- **A recurrent return halves the modulus at most** (stage S4, Problem 4.3). If, in addition, the
return value `f^{k+1}(0)` lies in `P_{n+2}(0)` (the critical orbit returns to the depth-`n + 2`
critical piece at time `k + 1`), the ring of depth `n + 1` around `v` is the ring around `0`, and
`mod(P_{n+1}(0) ∖ P_{n+2}(0)) ≤ 2 · mod(P_{n+k+2}(0) ∖ P_{n+k+3}(0))`: the ring `k + 1` levels deeper
has at least half the modulus, at the cost of the single double cover of the first return. -/
theorem pacman_ring_modulus_recurrent {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {m k n : ℕ}
    (hP : (d.toBase h hρ).IsPacman m (k + 1)) (hmn : m ≤ n)
    (hy : (0 : ℂ) ∈ (d.toBase h hρ).domain (n + k + 3))
    (hn0 : (d.toBase h hρ).NestedAt (n + k + 1) 0) (hn1 : (d.toBase h hρ).NestedAt (n + k + 2) 0)
    (hv : (fc c)^[k + 1] 0 ∈ (d.toBase h hρ).piece (n + 2) 0) :
    (d.toBase h hρ).ringMod (n + 1) 0 ≤ 2 * (d.toBase h hρ).ringMod (n + k + 2) 0 := by
  set B := d.toBase h hρ with hB
  have hy2 : (0 : ℂ) ∈ B.domain (n + 2) := B.mem_domain_of_le (by omega) hy
  have e2 : B.piece (n + 2) ((fc c)^[k + 1] 0) = B.piece (n + 2) 0 := B.piece_eq_of_mem hv
  have hv1 : (fc c)^[k + 1] 0 ∈ B.piece (n + 1) 0 := B.piece_succ_subset hy2 hv
  have e1 : B.piece (n + 1) ((fc c)^[k + 1] 0) = B.piece (n + 1) 0 := B.piece_eq_of_mem hv1
  have := pacman_ring_modulus h hc d hρ hP hmn hy hn0 hn1
  unfold PuzzleBase.ringMod PuzzleBase.ring at this ⊢
  rwa [e1, e2] at this

end

end MLC.Quadratic

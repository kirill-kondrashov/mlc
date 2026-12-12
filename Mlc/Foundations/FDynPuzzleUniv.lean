import Mlc.Foundations.FDynPuzzleSimple
import Mlc.Foundations.FWindLogLift

/-!
# `f` is univalent on a piece without the critical value

Let `U` be a connected open set all of whose loops have winding number `0` around every point
outside `U` (a *winding-simple* set), and `c ∉ U`. Then `w ↦ w - c` has a holomorphic logarithm on
`U` (`exists_holomorphic_log_of_loops`), hence a holomorphic square root `s`, and:

* `f⁻¹(U) = s(U) ⊔ (-s)(U)`, a disjoint union of two open connected sets (open mapping theorem),
  so these are the two components of the preimage;
* `f` maps each of them bijectively onto `U` with holomorphic inverse `±s`.

With `puzzle_pieces_simply_connected` (the pieces are winding-simple), **a puzzle piece
`P_{n+1}(x)` whose image piece `P_n(f x)` does not contain the critical value `c` is mapped
conformally onto `P_n(f x)` by `f`** (`puzzle_piece_univalent`).
-/

open Complex Filter Topology Metric Set
open scoped Real
open MLC.Foundations.Wind

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

/-- An open-set condition for simple connectivity: every loop in `U` has winding number `0` around
every point outside `U`. -/
def WindingSimple (U : Set ℂ) : Prop :=
  ∀ γ : C(𝕀, ℂ), (∀ t, γ t ∈ U) → γ 0 = γ 1 → ∀ a : ℂ, a ∉ U → windingNumber γ a = 0

/-- **A holomorphic square root of `w - c`** on a winding-simple domain not containing `c`. -/
theorem exists_sqrt_branch {c : ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) (hcU : c ∉ U)
    (hW : WindingSimple U) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ ∀ w ∈ U, s w ^ 2 = w - c := by
  have hh : DifferentiableOn ℂ (fun w : ℂ => w - c) U := by fun_prop
  have hh0 : ∀ w ∈ U, w - c ≠ 0 := fun w hw h0 => hcU (by rwa [sub_eq_zero.1 h0] at hw)
  obtain ⟨L, hL, hLe⟩ := exists_holomorphic_log_of_loops hU hUc hh hh0 (by
    intro κ q hκ hκ01 hq
    have : windingNumber κ c = windingNumber q 0 :=
      windingNumber_congr (fun t => by rw [hq t]; ring)
    rw [← this]
    exact hW κ hκ hκ01 c hcU)
  refine ⟨fun w => Complex.exp (L w / 2), (hL.div_const 2).cexp, fun w hw => ?_⟩
  show Complex.exp (L w / 2) ^ 2 = w - c
  rw [sq, ← Complex.exp_add, ← hLe w hw]
  congr 1
  ring

/-- Two points of an open set. -/
lemma exists_two_points {U : Set ℂ} (hU : IsOpen U) {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    ∃ w₁ ∈ U, w₁ ≠ w₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU w₀ hw₀
  refine ⟨w₀ + (ε / 2 : ℝ), hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith
  · intro h
    have : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination h
    have := (Complex.ofReal_eq_zero.1 this)
    linarith

/-- The image of `U` under a holomorphic square root of `w - c` is open and connected, and `f`
inverts it. -/
theorem branch_image {c : ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hg2 : ∀ w ∈ U, g w ^ 2 = w - c) :
    IsOpen (g '' U) ∧ IsConnected (g '' U) := by
  refine ⟨?_, hUc.image g hg.continuousOn⟩
  have han : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  rcases han.is_constant_or_isOpen hUc.isPreconnected with ⟨w, hw⟩ | hopen
  · exfalso
    obtain ⟨w₀, hw₀⟩ := hUc.nonempty
    obtain ⟨w₁, hw₁, hne⟩ := exists_two_points hU hw₀
    have h1 : g w₀ ^ 2 = g w₁ ^ 2 := by rw [hw w₀ hw₀, hw w₁ hw₁]
    rw [hg2 w₀ hw₀, hg2 w₁ hw₁] at h1
    exact hne (by linear_combination -h1)
  · exact hopen U subset_rfl hU

/-- **The preimage of `U` splits into the images of the two branches.** If `g` is a holomorphic
square root of `w - c` on `U` (open, connected, `c ∉ U`), then `g(U)` is a connected component of
`f⁻¹(U)`, the other one being `(-g)(U)`. -/
theorem branch_component {c : ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) (hcU : c ∉ U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hg2 : ∀ w ∈ U, g w ^ 2 = w - c) {w₀ : ℂ}
    (hw₀ : w₀ ∈ U) : connectedComponentIn (fc c ⁻¹' U) (g w₀) = g '' U := by
  have hng : DifferentiableOn ℂ (fun w => -g w) U := hg.neg
  have hng2 : ∀ w ∈ U, (-g w) ^ 2 = w - c := fun w hw => by rw [neg_sq]; exact hg2 w hw
  obtain ⟨hAo, hAc⟩ := branch_image hU hUc hg hg2
  obtain ⟨hBo, hBc⟩ := branch_image hU hUc hng hng2
  have hfg : ∀ w ∈ U, fc c (g w) = w := fun w hw => by
    simp only [fc]; rw [hg2 w hw]; ring
  have hfng : ∀ w ∈ U, fc c (-g w) = w := fun w hw => by
    simp only [fc]; rw [hng2 w hw]; ring
  have hsplit : fc c ⁻¹' U = g '' U ∪ (fun w => -g w) '' U := by
    ext z
    constructor
    · intro hz
      have hz' : fc c z ∈ U := hz
      have hsq : z ^ 2 = g (fc c z) ^ 2 := by
        rw [hg2 _ hz']; simp [fc]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
      · exact Or.inl ⟨fc c z, hz', h1.symm⟩
      · exact Or.inr ⟨fc c z, hz', by show -g (fc c z) = z; exact h1.symm⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · show fc c (g w) ∈ U
        rw [hfg w hw]; exact hw
      · show fc c (-g w) ∈ U
        rw [hfng w hw]; exact hw
  have hdisj : Disjoint (g '' U) ((fun w => -g w) '' U) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, h⟩
    have h' : -g w₂ = g w₁ := h
    have hsq : w₁ - c = w₂ - c := by
      rw [← hg2 w₁ hw₁, ← hg2 w₂ hw₂, ← h']; ring
    have hw12 : w₁ = w₂ := by linear_combination hsq
    subst hw12
    have hz : g w₁ = 0 := by linear_combination (-1 / 2 : ℂ) * h'
    have : w₁ - c = 0 := by rw [← hg2 w₁ hw₁, hz]; ring
    exact hcU (by rwa [sub_eq_zero.1 this] at hw₁)
  have hgw₀ : g w₀ ∈ fc c ⁻¹' U := by
    show fc c (g w₀) ∈ U
    rw [hfg w₀ hw₀]; exact hw₀
  apply Subset.antisymm
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hAo hBo hdisj
      (hsplit ▸ connectedComponentIn_subset _ _) ⟨g w₀, mem_connectedComponentIn hgw₀, w₀, hw₀, rfl⟩
  · exact hAc.isPreconnected.subset_connectedComponentIn ⟨w₀, hw₀, rfl⟩
      (hsplit ▸ subset_union_left)

/-- **Univalent inverse branch.** On a winding-simple connected open `U ∌ c`, `f` maps the component
of `f⁻¹(U)` through `x` bijectively onto `U`, with a holomorphic inverse `g`. -/
theorem exists_univalent_inverse {c : ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hcU : c ∉ U) (hW : WindingSimple U) {x : ℂ} (hx : fc c x ∈ U) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ w ∈ U, fc c (g w) = w) ∧
      g '' U = connectedComponentIn (fc c ⁻¹' U) x ∧
      ∀ z ∈ connectedComponentIn (fc c ⁻¹' U) x, g (fc c z) = z := by
  obtain ⟨s, hs, hs2⟩ := exists_sqrt_branch hU hUc hcU hW
  have hx2 : x ^ 2 = s (fc c x) ^ 2 := by rw [hs2 _ hx]; simp [fc]
  have key : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → (∀ w ∈ U, g w ^ 2 = w - c) →
      g (fc c x) = x → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ (∀ w ∈ U, fc c (g w) = w) ∧
        g '' U = connectedComponentIn (fc c ⁻¹' U) x ∧
        ∀ z ∈ connectedComponentIn (fc c ⁻¹' U) x, g (fc c z) = z := by
    intro g hg hg2 hgx
    have hcomp : connectedComponentIn (fc c ⁻¹' U) x = g '' U := by
      rw [← hgx]; exact branch_component hU hUc hcU hg hg2 hx
    have hfg : ∀ w ∈ U, fc c (g w) = w := fun w hw => by
      simp only [fc]; rw [hg2 w hw]; ring
    refine ⟨g, hg, hfg, hcomp.symm, ?_⟩
    rw [hcomp]
    rintro _ ⟨w, hw, rfl⟩
    rw [hfg w hw]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hx2 with h1 | h1
  · exact key s hs hs2 h1.symm
  · refine key (fun w => -s w) hs.neg (fun w hw => by rw [neg_sq]; exact hs2 w hw) ?_
    show -s (fc c x) = x
    exact h1.symm

/-! ## Univalence of `f` on the puzzle pieces -/

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- The piece of depth `n + 1` is the component of the preimage of the piece of depth `n`. -/
lemma piece_succ_eq {n : ℕ} {x : ℂ} (hx : x ∈ B.domain (n + 1)) :
    B.piece (n + 1) x = connectedComponentIn (fc c ⁻¹' B.piece n (fc c x)) x := by
  apply Subset.antisymm
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (B.mem_piece_self hx) ?_
    intro z hz
    have := B.image_piece_succ hx
    show fc c z ∈ B.piece n (fc c x)
    rw [← this]
    exact ⟨z, hz, rfl⟩
  · unfold piece
    rw [domain_succ]
    exact connectedComponentIn_mono x (preimage_mono (connectedComponentIn_subset _ _))

end PuzzleBase

/-- **`f` is univalent on a piece whose image piece avoids the critical value** (stage S3,
conditional route). Over a ray datum `d`, if the piece `P_n(f x)` does not contain the critical
value `c`, then `f` maps `P_{n+1}(x)` bijectively onto `P_n(f x)`, with a holomorphic inverse `g`:
`f : P_{n+1}(x) → P_n(f x)` is a conformal isomorphism. -/
theorem puzzle_piece_univalent {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {x : ℂ}
    (hx : x ∈ (d.toBase h hρ).domain (n + 1))
    (hcrit : c ∉ (d.toBase h hρ).piece n (fc c x)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g ((d.toBase h hρ).piece n (fc c x)) ∧
      (∀ w ∈ (d.toBase h hρ).piece n (fc c x), fc c (g w) = w) ∧
      g '' (d.toBase h hρ).piece n (fc c x) = (d.toBase h hρ).piece (n + 1) x ∧
      (∀ z ∈ (d.toBase h hρ).piece (n + 1) x, g (fc c z) = z) := by
  set B := d.toBase h hρ with hB
  have hx' : fc c x ∈ B.domain n := by rw [PuzzleBase.domain_succ] at hx; exact hx
  have hUc : IsConnected (B.piece n (fc c x)) := isConnected_connectedComponentIn_iff.2 hx'
  have hW : WindingSimple (B.piece n (fc c x)) := fun γ hγ hl a ha =>
    puzzle_pieces_simply_connected h hc d hρ n (fc c x) γ hγ hl ha
  obtain ⟨g, hg, hfg, hgim, hgl⟩ := exists_univalent_inverse (B.isOpen_piece n (fc c x)) hUc hcrit
    hW (x := x) (B.mem_piece_self hx')
  rw [← B.piece_succ_eq hx] at hgim hgl
  exact ⟨g, hg, hfg, hgim, hgl⟩

/-- `f` is injective on a piece of depth `n + 1` whose image piece avoids the critical value. -/
lemma puzzle_piece_injOn {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {x : ℂ}
    (hx : x ∈ (d.toBase h hρ).domain (n + 1))
    (hcrit : c ∉ (d.toBase h hρ).piece n (fc c x)) :
    Set.InjOn (fc c) ((d.toBase h hρ).piece (n + 1) x) := by
  obtain ⟨g, -, -, -, hgl⟩ := puzzle_piece_univalent h hc d hρ n hx hcrit
  intro z₁ hz₁ z₂ hz₂ he
  rw [← hgl z₁ hz₁, ← hgl z₂ hz₂, he]

/-- **`f^n` is a conformal isomorphism of a piece onto a depth-`0` piece when the critical value
avoids the intermediate pieces** (stage S3, conditional route). Over a ray datum `d`, if
`c ∉ P_j(f^{n-j} x)` for `0 ≤ j < n`, then `f^n` is injective on `P_n(x)` and maps it onto
`P_0(f^n x)`; together with the holomorphy of `f^n`, a biholomorphism. -/
theorem puzzle_iterate_conformal {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ (n : ℕ) (x : ℂ), x ∈ (d.toBase h hρ).domain n →
      (∀ j < n, c ∉ (d.toBase h hρ).piece j ((fc c)^[n - j] x)) →
      Set.InjOn ((fc c)^[n]) ((d.toBase h hρ).piece n x) ∧
        (fc c)^[n] '' (d.toBase h hρ).piece n x =
          (d.toBase h hρ).piece 0 ((fc c)^[n] x) := by
  intro n
  induction n with
  | zero =>
    intro x hx _
    refine ⟨fun z₁ _ z₂ _ he => by simpa using he, ?_⟩
    simp
  | succ n ih =>
    intro x hx hcrit
    refine ⟨?_, (d.toBase h hρ).image_piece_iterate hx⟩
    have hx' : fc c x ∈ (d.toBase h hρ).domain n := by
      rw [PuzzleBase.domain_succ] at hx; exact hx
    have h1 : c ∉ (d.toBase h hρ).piece n (fc c x) := by
      have := hcrit n (Nat.lt_succ_self n)
      simpa using this
    have h2 : ∀ j < n, c ∉ (d.toBase h hρ).piece j ((fc c)^[n - j] (fc c x)) := by
      intro j hj
      have := hcrit j (Nat.lt_succ_of_lt hj)
      have hnj : n + 1 - j = (n - j) + 1 := by omega
      rw [hnj, Function.iterate_succ_apply] at this
      exact this
    obtain ⟨hinj, -⟩ := ih (fc c x) hx' h2
    have hf := puzzle_piece_injOn h hc d hρ n hx h1
    intro z₁ hz₁ z₂ hz₂ he
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at he
    have hmem : ∀ z ∈ (d.toBase h hρ).piece (n + 1) x,
        fc c z ∈ (d.toBase h hρ).piece n (fc c x) := fun z hz => by
      rw [← (d.toBase h hρ).image_piece_succ hx]; exact ⟨z, hz, rfl⟩
    exact hf hz₁ hz₂ (hinj (hmem z₁ hz₁) (hmem z₂ hz₂) he)

/-- **The critical piece is the whole preimage** (stage S3, conditional route). If the piece
`P_n(f x)` contains the critical value `c`, then `P_{n+1}(x)` contains the critical point `0` and
is the whole preimage `f⁻¹(P_n(f x))`: every component of the preimage maps onto `P_n(f x) ∋ c`, so
contains a preimage of `c`, which is `0`. Thus `f : P_{n+1}(x) → P_n(f x)` is a proper map of degree
`2`, two to one off `c`, with the fibre `{±√(w - c)}`. -/
theorem puzzle_critical_piece {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {x : ℂ}
    (hx : x ∈ (d.toBase h hρ).domain (n + 1))
    (hcrit : c ∈ (d.toBase h hρ).piece n (fc c x)) :
    (0 : ℂ) ∈ (d.toBase h hρ).piece (n + 1) x ∧
      (d.toBase h hρ).piece (n + 1) x = fc c ⁻¹' (d.toBase h hρ).piece n (fc c x) := by
  set B := d.toBase h hρ with hB
  have hx' : fc c x ∈ B.domain n := by rw [PuzzleBase.domain_succ] at hx; exact hx
  have hUc : IsPreconnected (B.piece n (fc c x)) := isPreconnected_connectedComponentIn
  have hUo : IsOpen (B.piece n (fc c x)) := B.isOpen_piece n (fc c x)
  have key : ∀ y, fc c y ∈ B.piece n (fc c x) →
      (0 : ℂ) ∈ connectedComponentIn (fc c ⁻¹' B.piece n (fc c x)) y := by
    intro y hy
    have himg := image_connectedComponentIn_preimage (differentiable_fc c).continuous
      (isOpenMap_fc c) (fun _ hB => isBounded_preimage_fc c hB) hUo hy
    rw [hUc.connectedComponentIn hy] at himg
    obtain ⟨v, hv, hvc⟩ : c ∈ fc c '' connectedComponentIn (fc c ⁻¹' B.piece n (fc c x)) y := by
      rw [himg]; exact hcrit
    have hv0 : v = 0 := by
      have : v ^ 2 = 0 := by simp only [fc] at hvc; linear_combination hvc
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rwa [hv0] at hv
  have hxx := key x (B.mem_piece_self hx')
  refine ⟨?_, ?_⟩
  · rw [B.piece_succ_eq hx]; exact hxx
  · rw [B.piece_succ_eq hx]
    ext z
    constructor
    · intro hz
      exact connectedComponentIn_subset _ _ hz
    · intro hz
      have hz0 := key z hz
      have h1 := connectedComponentIn_eq hxx
      have h2 := connectedComponentIn_eq hz0
      rw [h1, ← h2]
      exact mem_connectedComponentIn (show z ∈ fc c ⁻¹' B.piece n (fc c x) from hz)

end

end MLC.Quadratic

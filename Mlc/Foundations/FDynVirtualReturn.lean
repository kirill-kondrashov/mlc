import Mlc.Foundations.FDynPacmanCut

/-!
# The first return map to a piece, and the virtual return

For a piece `U = P_m(x)` the **first return map** of `f` to `U` is defined on the points `z ∈ U` whose
orbit comes back to `U`; its domain is a disjoint union of branches `P_{m+j}(z)`, each mapped by `f^j`
onto `U` (`returnBranch_image`), with the time `j` constant on the branch (`ReturnsAt.const`) and two
branches equal or disjoint (`returnBranch_eq_or_disjoint`). The domain is open (`isOpen_returnDomain`).

For the **critical piece** `U = P_m(0)` the structure of the branches is the following
(`firstReturn_univalent_or_pacman`): the branch through the critical point, if the critical orbit
returns, is the pacman of `FDynPacman` (a double cover, `IsPacman`); every other branch is a conformal
isomorphism onto `U`.

The **virtual return** is the case in which the critical orbit does not return to `U`
(`NonReturning`): then `0` is not in the domain of the return map, every branch is univalent
(`virtual_branches_univalent`), and the return map is an infinite family of conformal sheets over `U`
with no critical point: the shape of the near-degenerate regime of Problem 4.4, where the small Julia
set is the Cantor set `virtualJulia` of the points that return forever. The virtual Julia set is
forward invariant under the return map (`retMap_mem_virtualJulia`).

By hand: in the survey the virtual levels are built on a quadratic-like map extended along curves and
the pieces are not those of the Yoccoz puzzle at `α`. The object here is the puzzle version, over a ray
datum; it fixes the shape (infinitely many univalent sheets, or one double cover) but proves nothing
about moduli or about the dependence on the relative period.
-/

open Complex Filter Topology Set
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- `j` is the **first return time** of `z ∈ P_m(x)` to `P_m(x)`. -/
def ReturnsAt (m : ℕ) (x z : ℂ) (j : ℕ) : Prop :=
  0 < j ∧ z ∈ B.piece m x ∧ (fc c)^[j] z ∈ B.piece m x ∧
    ∀ i, 0 < i → i < j → (fc c)^[i] z ∉ B.piece m x

/-- The domain of the first return map to `P_m(x)`. -/
def returnDomain (m : ℕ) (x : ℂ) : Set ℂ := {z | ∃ j, B.ReturnsAt m x z j}

variable {B} {m : ℕ} {x z : ℂ} {j : ℕ}

lemma ReturnsAt.mem_domain (hz : B.ReturnsAt m x z j) : z ∈ B.domain (m + j) := by
  obtain ⟨-, -, hj, -⟩ := hz
  have h1 : (fc c)^[j] z ∈ B.domain m := B.piece_subset_domain _ _ hj
  show (fc c)^[m + j] z ∈ B.base0
  rw [Function.iterate_add_apply]
  exact h1

/-- **The branch of the first return map through `z`** lies in `U`. -/
lemma ReturnsAt.branch_subset (hz : B.ReturnsAt m x z j) :
    B.piece (m + j) z ⊆ B.piece m x := by
  have h1 : B.piece (m + j) z ⊆ B.piece m z := B.piece_mono hz.mem_domain
  rwa [B.piece_eq_of_mem hz.2.1] at h1

/-- **The branch is mapped onto `U` by `f^j`.** -/
lemma ReturnsAt.branch_image (hz : B.ReturnsAt m x z j) :
    (fc c)^[j] '' B.piece (m + j) z = B.piece m x := by
  rw [B.image_piece_iterate_le (by omega) hz.mem_domain, Nat.add_sub_cancel]
  exact B.piece_eq_of_mem hz.2.2.1

/-- **The return time is constant on the branch.** -/
lemma ReturnsAt.const (hz : B.ReturnsAt m x z j) {w : ℂ} (hw : w ∈ B.piece (m + j) z) :
    B.ReturnsAt m x w j := by
  refine ⟨hz.1, hz.branch_subset hw, ?_, ?_⟩
  · rw [← hz.branch_image]; exact ⟨w, hw, rfl⟩
  · intro i hi hij hwi
    have hmem : (fc c)^[i] w ∈ B.piece (m + j - i) ((fc c)^[i] z) := by
      rw [← B.image_piece_iterate_le (by omega) hz.mem_domain]; exact ⟨w, hw, rfl⟩
    have hzi : (fc c)^[i] z ∈ B.domain (m + j - i) := by
      have : z ∈ B.domain (m + j - i + i) := by
        rw [Nat.sub_add_cancel (by omega)]; exact hz.mem_domain
      exact PuzzleBase.iterate_mem_domain this
    have hwd : (fc c)^[i] w ∈ B.domain (m + j - i) := B.piece_subset_domain _ _ hmem
    have e1 : B.piece (m + j - i) ((fc c)^[i] w) = B.piece (m + j - i) ((fc c)^[i] z) :=
      B.piece_eq_of_mem hmem
    have hsub : B.piece (m + j - i) ((fc c)^[i] w) ⊆ B.piece m ((fc c)^[i] w) :=
      B.piece_subset_of_le (by omega) hwd
    have e2 : B.piece m ((fc c)^[i] w) = B.piece m x := B.piece_eq_of_mem hwi
    apply hz.2.2.2 i hi hij
    have hz' : (fc c)^[i] z ∈ B.piece (m + j - i) ((fc c)^[i] w) := by
      rw [e1]; exact B.mem_piece_self hzi
    rw [← e2]; exact hsub hz'

/-- The first return time is unique. -/
lemma ReturnsAt.unique {j' : ℕ} (hz : B.ReturnsAt m x z j) (hz' : B.ReturnsAt m x z j') : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hz'.2.2.2 j hz.1 h hz.2.2.1
  · exact hz.2.2.2 j' hz'.1 h hz'.2.2.1

/-- **Two branches of the first return map are equal or disjoint.** -/
theorem returnBranch_eq_or_disjoint {z' : ℂ} {j' : ℕ} (hz : B.ReturnsAt m x z j)
    (hz' : B.ReturnsAt m x z' j') :
    B.piece (m + j) z = B.piece (m + j') z' ∨ Disjoint (B.piece (m + j) z) (B.piece (m + j') z') := by
  by_cases hd : Disjoint (B.piece (m + j) z) (B.piece (m + j') z')
  · exact Or.inr hd
  · left
    obtain ⟨w, hw, hw'⟩ := Set.not_disjoint_iff.1 hd
    have e : j = j' := (hz.const hw).unique (hz'.const hw')
    subst e
    rw [← B.piece_eq_of_mem hw, ← B.piece_eq_of_mem hw']

/-- The domain of the first return map is open. -/
lemma isOpen_returnDomain (m : ℕ) (x : ℂ) : IsOpen (B.returnDomain m x) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro z ⟨j, hz⟩
  exact ⟨B.piece (m + j) z, fun w hw => ⟨j, hz.const hw⟩, B.isOpen_piece _ _,
    B.mem_piece_self hz.mem_domain⟩

lemma returnDomain_subset (m : ℕ) (x : ℂ) : B.returnDomain m x ⊆ B.piece m x :=
  fun _ ⟨_, hz⟩ => hz.2.1

/-- The first return time (`0` off the domain of the return map). -/
def retTime (m : ℕ) (x z : ℂ) : ℕ := by
  classical
  exact if h : ∃ j, B.ReturnsAt m x z j then Nat.find h else 0

/-- The first return map to `P_m(x)`. -/
def retMap (m : ℕ) (x z : ℂ) : ℂ := (fc c)^[B.retTime m x z] z

lemma ReturnsAt.retTime_eq (hz : B.ReturnsAt m x z j) : B.retTime m x z = j := by
  classical
  have h : ∃ j, B.ReturnsAt m x z j := ⟨j, hz⟩
  have : B.retTime m x z = Nat.find h := by simp [retTime, h]
  rw [this]
  exact (Nat.find_spec h).unique hz

lemma retMap_mem_piece (hz : z ∈ B.returnDomain m x) : B.retMap m x z ∈ B.piece m x := by
  obtain ⟨j, hj⟩ := hz
  rw [retMap, hj.retTime_eq]
  exact hj.2.2.1

/-- **The virtual Julia set of the return to `P_m(x)`**: the points that return forever. -/
def virtualJulia (m : ℕ) (x : ℂ) : Set ℂ :=
  {z | ∀ n, (B.retMap m x)^[n] z ∈ B.returnDomain m x}

lemma retMap_mem_virtualJulia (hz : z ∈ B.virtualJulia m x) : B.retMap m x z ∈ B.virtualJulia m x :=
  fun n => by
    have := hz (n + 1)
    rwa [Function.iterate_succ_apply] at this

lemma virtualJulia_subset_returnDomain : B.virtualJulia m x ⊆ B.returnDomain m x :=
  fun z hz => by simpa using hz 0

/-- The critical orbit does not return to the critical piece of depth `m`. -/
def NonReturning (m : ℕ) : Prop := ∀ j, 0 < j → (fc c)^[j] 0 ∉ B.piece m 0

end PuzzleBase

/-- **The branches of the first return map to the critical piece are univalent, except the central
one.** Over a ray datum, `z` has first return time `j` to `P_m(0)`. Then `f^j` maps `P_{m+j}(z)` onto
`P_m(0)`, and either `0 ∈ P_{m+j}(z)`, in which case `j` is the first return time of the critical orbit
and the branch is the pacman of `FDynPacman` (`IsPacman m j`), or `f^j` is injective on the branch. -/
theorem firstReturn_univalent_or_pacman {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {m j : ℕ} {z : ℂ}
    (hz : (d.toBase h hρ).ReturnsAt m 0 z j) :
    (fc c)^[j] '' (d.toBase h hρ).piece (m + j) z = (d.toBase h hρ).piece m 0 ∧
      (((0 : ℂ) ∈ (d.toBase h hρ).piece (m + j) z ∧ (d.toBase h hρ).IsPacman m j) ∨
        Set.InjOn ((fc c)^[j]) ((d.toBase h hρ).piece (m + j) z)) := by
  set B := d.toBase h hρ with hB
  refine ⟨hz.branch_image, ?_⟩
  by_cases h0 : (0 : ℂ) ∈ B.piece (m + j) z
  · left
    refine ⟨h0, ?_⟩
    have h0' := hz.const h0
    exact ⟨h0'.1, B.piece_subset_domain _ _ h0, h0'.2.2.1, fun i hi hij => h0'.2.2.2 i hi hij⟩
  · right
    refine (puzzle_iterate_injOn_shifted h hc d hρ m j z hz.mem_domain ?_).1
    intro i hi hmem
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact h0 (by simpa using hmem)
    · have hzi : (fc c)^[i] z ∈ B.domain (m + j - i) := by
        have : z ∈ B.domain (m + j - i + i) := by
          rw [Nat.sub_add_cancel (by omega)]; exact hz.mem_domain
        exact PuzzleBase.iterate_mem_domain this
      have e1 : B.piece (m + j - i) 0 = B.piece (m + j - i) ((fc c)^[i] z) :=
        B.piece_eq_of_mem hmem
      have hzp : (fc c)^[i] z ∈ B.piece (m + j - i) 0 := by
        rw [e1]; exact B.mem_piece_self hzi
      have h00 : (0 : ℂ) ∈ B.domain (m + j - i) := B.piece_subset_domain _ _ hmem
      have hsub : B.piece (m + j - i) 0 ⊆ B.piece m 0 := B.piece_subset_of_le (by omega) h00
      exact hz.2.2.2 i hi0 hi (hsub hzp)

/-- **The virtual return: every branch of the first return map to the critical piece is a conformal
isomorphism onto it when the critical orbit does not return.** The critical point is not in the domain
of the return map, which has infinitely many univalent sheets over `P_m(0)` and no critical point. -/
theorem virtual_branches_univalent {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {m j : ℕ} {z : ℂ}
    (hnr : (d.toBase h hρ).NonReturning m) (hz : (d.toBase h hρ).ReturnsAt m 0 z j) :
    Set.InjOn ((fc c)^[j]) ((d.toBase h hρ).piece (m + j) z) ∧
      (fc c)^[j] '' (d.toBase h hρ).piece (m + j) z = (d.toBase h hρ).piece m 0 := by
  obtain ⟨himg, hcase⟩ := firstReturn_univalent_or_pacman h hc d hρ hz
  refine ⟨?_, himg⟩
  rcases hcase with ⟨-, hP⟩ | hinj
  · exact absurd hP.returns (hnr j hP.pos)
  · exact hinj

/-- **Pacman or virtual return.** If the critical point lies in `K_c` and its orbit avoids the rays,
then for every depth `m`, either the critical orbit never returns to `P_m(0)` (the virtual return, all
branches univalent) or it has a first return time, and the branch of the return map through `0` is the
pacman. -/
theorem critical_return_dichotomy {c : ℂ} (B : PuzzleBase c) (h0 : (0 : ℂ) ∈ K c)
    (hΓ : ∀ n, (fc c)^[n] 0 ∉ B.Γ) (m : ℕ) : B.NonReturning m ∨ ∃ k, B.IsPacman m k := by
  by_cases hret : ∃ k, 0 < k ∧ (fc c)^[k] 0 ∈ B.piece m 0
  · exact Or.inr (exists_isPacman_of_return B h0 hΓ hret)
  · left
    intro j hj hmem
    exact hret ⟨j, hj, hmem⟩

end

end MLC.Quadratic

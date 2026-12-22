import Mlc.Foundations.FDynPuzzleDepth0
import Mlc.Foundations.FDynRaySep
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# At least `q` pieces of depth `0` for `q` rays at `α`

`FDynPuzzleDepth0` shows that the pieces of depth `0` are finitely many, each meeting the exterior in
a sector. This file gives the converse bound: two rays of the datum landing at `α` separate the
exterior sectors on the two sides (`rays_separate`), so points of different sectors are in different
pieces.

* `piece_zero_not_mem_of_separated`: if the rays of angles `θ₁ < θ₂ < θ₁ + 1` (each an angle of `Θ`
  up to `1`) bound the sector of `x` on one side and the sector of `y` on the other, then
  `y ∉ P_0(x)`.
* `puzzle_depth0_ge_sectors`: if `Θ` contains angles `t 0 < … < t (q-1) < t 0 + 1` (a cyclic chain of `q`
  rays), the puzzle has at least `q` pieces of depth `0`.
* `puzzle_depth0_ge_card`: for a datum whose `q` angles lie in `[0, 1)`, there are at least `q` pieces
  of depth `0`.

By hand: together with the finiteness this says that for a datum with `q` rays at `α` the depth-`0`
puzzle has between `q` and (the number of sectors) pieces; the critical piece is one of them. What is
not proved is the identification of the critical piece's sector with the relative rotation number, and
the dynamics of the sectors under `f` (the rotation of the cycle, which uses the doubling map on `Θ`).
-/

open Complex Filter Topology Set
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

/-- An angle that is an angle of `Θ` up to an integer. -/
def RayData.OnΘ (d : RayData c ψ) (θ : ℝ) : Prop :=
  ∃ q ∈ d.Θ, ∃ k : ℤ, (q : ℝ) + k = θ

/-- The ray of angle `θ + k` is the ray of angle `θ`, for an integer `k`. -/
lemma extRay_add_int (ψ : ℂ → ℂ) (θ : ℝ) (k : ℤ) (s : ℝ) : extRay ψ (θ + k) s = extRay ψ θ s := by
  unfold extRay
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

lemma RayData.OnΘ.extRay_eq {d : RayData c ψ} {θ : ℝ} (hθ : d.OnΘ θ) :
    ∃ q ∈ d.Θ, extRay ψ θ = extRay ψ (q : ℝ) := by
  obtain ⟨q, hq, k, h⟩ := hθ
  refine ⟨q, hq, ?_⟩
  rw [← h]
  funext s
  exact extRay_add_int ψ _ k s

lemma RayData.OnΘ.land {d : RayData c ψ} {θ : ℝ} (hθ : d.OnΘ θ) :
    Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 d.α) := by
  obtain ⟨q, hq, he⟩ := hθ.extRay_eq
  rw [he]
  exact d.land q hq

lemma RayData.OnΘ.ray_mem_Γ {d : RayData c ψ} {θ : ℝ} (hθ : d.OnΘ θ) {s : ℝ} (hs : 0 < s) :
    extRay ψ θ s ∈ d.Γ := by
  obtain ⟨q, hq, he⟩ := hθ.extRay_eq
  rw [he]
  refine Or.inr (mem_iUnion₂.2 ⟨q, hq, ⟨s, mem_Ici.2 hs.le, ?_⟩⟩)
  exact rayG_of_ne _ _ _ hs.ne'

/-- **Two rays of the datum separate the depth-`0` pieces on their two sides.** Let the angles
`θ₁ < θ₂ < θ₁ + 1` be angles of `Θ` up to `1`. A point `x` of the exterior in the sector
`θ₁ < φ₁ < θ₂` and a point `y` in the sector `θ₂ < φ₂ < θ₁ + 1` are not in one piece of depth `0`. -/
theorem piece_zero_not_mem_of_separated (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) {θ₁ θ₂ : ℝ} (h₁ : d.OnΘ θ₁) (h₂ : d.OnΘ θ₂) (h12 : θ₁ < θ₂)
    (h21 : θ₂ < θ₁ + 1) {φ₁ φ₂ s₁ s₂ : ℝ} (hφ₁ : θ₁ < φ₁ ∧ φ₁ < θ₂)
    (hφ₂ : θ₂ < φ₂ ∧ φ₂ < θ₁ + 1) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    extRay ψ φ₂ s₂ ∉ (d.toBase h hρ).piece 0 (extRay ψ φ₁ s₁) := by
  set B := d.toBase h hρ with hB
  intro hy
  have hxD : extRay ψ φ₁ s₁ ∈ B.domain 0 := B.mem_domain_of_mem_piece hy
  have hopen : IsOpen (B.piece 0 (extRay ψ φ₁ s₁)) := B.isOpen_piece _ _
  have hconn : IsConnected (B.piece 0 (extRay ψ φ₁ s₁)) :=
    ⟨⟨_, hy⟩, isPreconnected_connectedComponentIn⟩
  have hpath := (hopen.isConnected_iff_isPathConnected.1 hconn)
  have hx : extRay ψ φ₁ s₁ ∈ B.piece 0 (extRay ψ φ₁ s₁) := B.mem_piece_self hxD
  have hj := hpath.joinedIn _ hx _ hy
  refine h.noPathAvoiding_rayGraph h12 h21 h₁.land h₂.land hφ₁ hφ₂ hs₁ hs₂
    ⟨hj.somePath.toContinuousMap, hj.somePath.source, hj.somePath.target, fun t hmem => ?_⟩
  have hpt : hj.somePath t ∈ B.domain 0 := B.piece_subset_domain _ _ (hj.somePath_mem t)
  rw [B.domain_zero] at hpt
  apply hpt.2
  rcases hmem with hz | ⟨s, hs, hz | hz⟩
  · exact Or.inl hz
  · have hz' : hj.somePath t = extRay ψ θ₁ s := hz
    rw [hz']; exact h₁.ray_mem_Γ hs
  · have hz' : hj.somePath t = extRay ψ θ₂ s := hz
    rw [hz']; exact h₂.ray_mem_Γ hs

/-- Between two reals there is an angle that is not in `Θ + ℤ`. -/
lemma exists_angle_off_Θ (d : RayData c ψ) {a b : ℝ} (hab : a < b) :
    ∃ φ ∈ Ioo a b, ∀ θ ∈ d.Θ, ∀ n : ℤ, φ ≠ (θ : ℝ) + n := by
  have hS : (⋃ θ ∈ d.Θ, range fun n : ℤ => (θ : ℝ) + n).Countable :=
    (d.Θ.countable_toSet).biUnion fun θ _ => countable_range _
  obtain ⟨φ, hφ, hφI⟩ := ((Set.Countable.dense_compl ℝ hS).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 hab))
  refine ⟨φ, hφI, fun θ hθ n hn => hφ ?_⟩
  exact mem_iUnion₂.2 ⟨θ, hθ, n, hn.symm⟩

/-- **Sector points of a cyclic chain of `q` rays.** Over a ray datum, for a cyclic chain of `q` angles of `Θ`
there are angles `φ i` off `Θ + ℤ` and a potential `0 < s < ρ` such that the points `ray (φ i) s`,
`i < q`, are in the domain of depth `0` and lie in pairwise different pieces of depth `0`. -/
theorem exists_sector_points (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℕ} (hq : 0 < q) (t : ℕ → ℝ) (hmono : ∀ i < q, t i < t (i + 1)) (hwrap : t q = t 0 + 1)
    (hΘ : ∀ i < q, ∃ θ ∈ d.Θ, (θ : ℝ) = t i) :
    ∃ (φ : ℕ → ℝ) (s : ℝ), 0 < s ∧ s < ρ ∧
      (∀ i < q, ∀ θ ∈ d.Θ, ∀ n : ℤ, φ i ≠ (θ : ℝ) + n) ∧
      (∀ i < q, extRay ψ (φ i) s ∈ (d.toBase h hρ).domain 0) ∧
      ∀ i j, i < j → j < q →
        (d.toBase h hρ).piece 0 (extRay ψ (φ i) s) ≠ (d.toBase h hρ).piece 0 (extRay ψ (φ j) s) := by
  set B := d.toBase h hρ with hB
  have hlt : ∀ i j, i < j → j ≤ q → t i < t j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | rfl
      · exact (ih hlt (by omega)).trans (hmono j (by omega))
      · exact hmono i (by omega)
  have hOn : ∀ i ≤ q, d.OnΘ (t i) := by
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · obtain ⟨θ, hθ, he⟩ := hΘ i hi
      exact ⟨θ, hθ, 0, by rw [he]; simp⟩
    · obtain ⟨θ, hθ, he⟩ := hΘ 0 hq
      exact ⟨θ, hθ, 1, by rw [hwrap, he]; simp⟩
  have hgood : ∀ i, ∃ φ, i < q → φ ∈ Ioo (t i) (t (i + 1)) ∧
      ∀ θ ∈ d.Θ, ∀ n : ℤ, φ ≠ (θ : ℝ) + n := by
    intro i
    by_cases hi : i < q
    · obtain ⟨φ, hφ, hφ'⟩ := exists_angle_off_Θ d (hmono i hi)
      exact ⟨φ, fun _ => ⟨hφ, hφ'⟩⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  choose φ hφ using hgood
  set s : ℝ := ρ / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsρ : s < ρ := by rw [hs]; linarith
  set x : ℕ → ℂ := fun i => extRay ψ (φ i) s with hx
  have hxD : ∀ i < q, x i ∈ B.domain 0 := by
    intro i hi
    rw [B.domain_zero]
    have := sectorSet_subset h d (ρ := ρ) (I := {φ i}) (fun φ' hφ' θ hθ n => by
      rw [mem_singleton_iff.1 hφ']; exact (hφ i hi).2 θ hθ n)
    exact this ⟨(s, φ i), ⟨⟨hs0, hsρ⟩, rfl⟩, rfl⟩
  have hne : ∀ i j, i < j → j < q → B.piece 0 (x i) ≠ B.piece 0 (x j) := by
    intro i j hij hjq heq
    have hxi : x i ∈ B.piece 0 (x i) := B.mem_piece_self (hxD i (by omega))
    rw [heq] at hxi
    have hφi := (hφ i (by omega)).1
    have hφj := (hφ j hjq).1
    have h1j : t (i + 1) ≤ t j := by
      rcases (show i + 1 ≤ j by omega).lt_or_eq with hlt' | heq'
      · exact (hlt _ _ hlt' hjq.le).le
      · rw [heq']
    have h12 : t (i + 1) < t (j + 1) := hlt _ _ (by omega) (by omega)
    have h0i : t 0 ≤ t i := by
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact le_rfl
      · exact (hlt 0 i hpos (by omega)).le
    have hjq1 : t (j + 1) ≤ t 0 + 1 := by
      rcases (show j + 1 ≤ q by omega).lt_or_eq with hlt' | heq'
      · have := hlt (j + 1) q hlt' le_rfl; rw [hwrap] at this; exact this.le
      · rw [heq', hwrap]
    have h21 : t (j + 1) < t (i + 1) + 1 := by
      have := hmono i (by omega)
      linarith
    refine piece_zero_not_mem_of_separated h d hρ (hOn _ (by omega)) (hOn _ (by omega)) h12 h21
      (φ₁ := φ j) (φ₂ := φ i + 1) (s₁ := s) (s₂ := s) ⟨by linarith [hφj.1], by linarith [hφj.2]⟩
      ⟨by linarith [hφi.1, hφi.2, hmono i (by omega)], by linarith [hφi.2]⟩ hs0 hs0 ?_
    have : extRay ψ (φ i + 1) s = x i := extRay_add_one ψ _ s
    rw [this]; exact hxi
  exact ⟨φ, s, hs0, hsρ, fun i hi => (hφ i hi).2, hxD, hne⟩

/-- **A cyclic chain of `q` rays gives at least `q` pieces of depth `0`.** Over a ray datum, let `t`
be angles with `t i < t (i+1)` for `i < q`, `t q = t 0 + 1`, and `t i` an angle of `Θ` (up to `1`)
for `i < q`. Then the pieces of depth `0` are at least `q` in number. -/
theorem puzzle_depth0_ge_sectors (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℕ} (hq : 0 < q) (t : ℕ → ℝ) (hmono : ∀ i < q, t i < t (i + 1)) (hwrap : t q = t 0 + 1)
    (hΘ : ∀ i < q, ∃ θ ∈ d.Θ, (θ : ℝ) = t i) :
    q ≤ (Set.range fun x : (d.toBase h hρ).domain 0 => (d.toBase h hρ).piece 0 x).ncard := by
  set B := d.toBase h hρ with hB
  obtain ⟨φ, s, hs0, hsρ, hoff, hxD, hne⟩ := exists_sector_points h d hρ hq t hmono hwrap hΘ
  set x : ℕ → ℂ := fun i => extRay ψ (φ i) s with hx
  -- the pieces through the sector points are `q` different pieces of depth `0`
  have hinj : Function.Injective fun i : Fin q => B.piece 0 (x i) := by
    intro i j hij
    by_contra hne'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt' | hlt'
    · exact hne i j hlt' j.2 hij
    · exact hne j i hlt' i.2 hij.symm
  have hsub : (Set.range fun i : Fin q => B.piece 0 (x i)) ⊆
      Set.range fun y : B.domain 0 => B.piece 0 y :=
    fun _ ⟨i, hi⟩ => ⟨⟨x i, hxD i i.2⟩, hi⟩
  calc q = Nat.card (Fin q) := by simp
    _ = (Set.range fun i : Fin q => B.piece 0 (x i)).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
    _ ≤ _ := Set.ncard_le_ncard hsub (puzzle_depth0_finite h d hρ)

/-- **At least `q` pieces of depth `0` for `q` rays at `α`.** Over a ray datum whose `q` angles lie in
`[0, 1)`, the puzzle has at least `q` pieces of depth `0`: the rays cut the exterior into `q` sectors,
and the sectors lie in pairwise different pieces. -/
theorem puzzle_depth0_ge_card (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h01 : ∀ θ ∈ d.Θ, 0 ≤ θ ∧ θ < 1) :
    d.Θ.card ≤ (Set.range fun x : (d.toBase h hρ).domain 0 => (d.toBase h hρ).piece 0 x).ncard := by
  have hq : 0 < d.Θ.card := Finset.card_pos.2 d.nonempty
  set e := d.Θ.orderEmbOfFin rfl with he
  set t : ℕ → ℝ := fun i =>
    if hi : i < d.Θ.card then ((e ⟨i, hi⟩ : ℚ) : ℝ) else ((e ⟨0, hq⟩ : ℚ) : ℝ) + 1 with ht
  have hmem : ∀ i : Fin d.Θ.card, (e i : ℚ) ∈ d.Θ := fun i => Finset.orderEmbOfFin_mem _ _ i
  refine puzzle_depth0_ge_sectors h d hρ hq t ?_ ?_ ?_
  · intro i hi
    simp only [ht, dite_eq_left hi]
    by_cases hi1 : i + 1 < d.Θ.card
    · rw [dite_eq_left hi1]
      exact_mod_cast e.strictMono (show (⟨i, hi⟩ : Fin d.Θ.card) < ⟨i + 1, hi1⟩ from by
        simp [Fin.lt_def])
    · rw [dite_eq_right hi1]
      have h1 := (h01 _ (hmem ⟨i, hi⟩)).2
      have h2 := (h01 _ (hmem ⟨0, hq⟩)).1
      have h1' : ((e ⟨i, hi⟩ : ℚ) : ℝ) < 1 := by exact_mod_cast h1
      have h2' : (0 : ℝ) ≤ ((e ⟨0, hq⟩ : ℚ) : ℝ) := by exact_mod_cast h2
      linarith
  · simp [ht, hq]
  · intro i hi
    refine ⟨(e ⟨i, hi⟩ : ℚ), hmem _, ?_⟩
    simp [ht, hi]

end

end MLC.Quadratic

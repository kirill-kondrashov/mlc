import Mlc.Foundations.FDynRaySep

/-!
# Pull-back of puzzle pieces under `z² + c`

This file is the abstract topological part of Yoccoz's puzzle (stage S3). Fix `c ∈ ℂ`,
`f = z² + c`, a level `ρ > 0` and a closed forward invariant set `Γ` (the union of the external
rays landing at a fixed point `α`, and `α`). The *domains* are
`D₀ = {G < ρ} ∖ Γ`, `D_n = f^{-n}(D₀)`, and the *piece of depth `n`* around `x ∈ D_n` is the
connected component `P_n(x)` of `D_n` containing `x`.

* **`image_connectedComponentIn_preimage`**: for a continuous, open, proper map `F : ℂ → ℂ` and
  an open set `S`, the image of the component of `F⁻¹(S)` through `x` is the whole component of
  `S` through `F x`. (`F(V)` is open, and closed in the component because `F` is proper.)
* **`PuzzleBase.image_piece`**: `f^n` maps `P_n(x)` onto `P₀(f^n x)`, and `f` maps `P_{n+1}(x)`
  onto `P_n(f x)`.
* **`PuzzleBase.piece_succ_subset`**: the pieces are nested, `P_{n+1}(x) ⊆ P_n(x)`, because
  `f(Γ) ⊆ Γ` and `G (f z) = 2 G z`.
* `RayData`: finitely many external rays whose angles are permuted by doubling, all landing at a
  fixed point `α` of `f`; its ray graph `Γ` is closed and forward invariant, so it gives a
  `PuzzleBase`. The existence of such a `RayData` for `c ∈ M` outside the main cardioid is the
  Douady–Hubbard theorem on the rays landing at the `α` fixed point, which is the hypothesis
  of the conditional route of S3 (the landing of rational rays, which is proved, does not say
  which rays land at `α`).
-/

open Complex Filter Topology Metric Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-! ## Components of preimages under a proper open map -/

/-- **A component of the preimage maps onto the component.** If `F : ℂ → ℂ` is continuous, open
and proper (preimages of bounded sets are bounded), and `S` is open, then `F` maps the connected
component of `F ⁻¹' S` through `x` onto the connected component of `S` through `F x`. -/
theorem image_connectedComponentIn_preimage {F : ℂ → ℂ} (hF : Continuous F) (hFo : IsOpenMap F)
    (hFp : ∀ B : Set ℂ, Bornology.IsBounded B → Bornology.IsBounded (F ⁻¹' B)) {S : Set ℂ}
    (hS : IsOpen S) {x : ℂ} (hx : F x ∈ S) :
    F '' connectedComponentIn (F ⁻¹' S) x = connectedComponentIn S (F x) := by
  set U := connectedComponentIn S (F x) with hUdef
  have hUo : IsOpen U := hS.connectedComponentIn
  have hUc : IsPreconnected U := isPreconnected_connectedComponentIn
  have hxU : F x ∈ U := mem_connectedComponentIn hx
  have hcomp : connectedComponentIn (F ⁻¹' S) x = connectedComponentIn (F ⁻¹' U) x := by
    apply Subset.antisymm
    · refine IsPreconnected.subset_connectedComponentIn isPreconnected_connectedComponentIn
        (mem_connectedComponentIn (show x ∈ F ⁻¹' S from hx)) ?_
      intro v hv
      have : F '' connectedComponentIn (F ⁻¹' S) x ⊆ U :=
        (isPreconnected_connectedComponentIn.image F hF.continuousOn).subset_connectedComponentIn
          ⟨x, mem_connectedComponentIn (show x ∈ F ⁻¹' S from hx), rfl⟩
          (image_subset_iff.2 (connectedComponentIn_subset _ _))
      exact this ⟨v, hv, rfl⟩
    · exact connectedComponentIn_mono x (preimage_mono (connectedComponentIn_subset _ _))
  rw [hcomp]
  set V := connectedComponentIn (F ⁻¹' U) x with hVdef
  have hVo : IsOpen V := (hUo.preimage hF).connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn (show x ∈ F ⁻¹' U from hxU)
  have hVU : F '' V ⊆ U := image_subset_iff.2 (connectedComponentIn_subset _ _)
  refine Subset.antisymm hVU ?_
  refine hUc.subset_of_closure_inter_subset (hFo _ hVo) ⟨F x, hxU, x, hxV, rfl⟩ ?_
  rintro y ⟨hycl, hyU⟩
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 hycl
  choose v hv hvu using hu
  have hbu : Bornology.IsBounded (range u) := Metric.isBounded_range_of_tendsto u hut
  have hbv : Bornology.IsBounded (range v) :=
    (hFp _ hbu).subset (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp [hvu]⟩)
  obtain ⟨r, hr⟩ := hbv.subset_closedBall 0
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : ℂ) r).tendsto_subseq (fun n => hr ⟨n, rfl⟩)
  have hFa : F a = y := by
    refine tendsto_nhds_unique ((hF.tendsto a).comp hlim) ?_
    have := hut.comp hφ.tendsto_atTop
    refine this.congr fun n => ?_
    simp [hvu]
  have haU : a ∈ F ⁻¹' U := by rw [mem_preimage, hFa]; exact hyU
  have ha : a ∈ V := by
    have hWo : IsOpen (connectedComponentIn (F ⁻¹' U) a) := (hUo.preimage hF).connectedComponentIn
    have haW : a ∈ connectedComponentIn (F ⁻¹' U) a := mem_connectedComponentIn haU
    obtain ⟨n, hn⟩ := (hlim.eventually (hWo.mem_nhds haW)).exists
    have h1 : connectedComponentIn (F ⁻¹' U) x = connectedComponentIn (F ⁻¹' U) (v (φ n)) :=
      connectedComponentIn_eq (hv (φ n))
    have h2 : connectedComponentIn (F ⁻¹' U) a = connectedComponentIn (F ⁻¹' U) (v (φ n)) :=
      connectedComponentIn_eq hn
    rw [hVdef, h1, ← h2]
    exact haW
  exact ⟨a, ha, hFa⟩

/-! ## The map `z² + c` is open and proper -/

lemma isOpenMap_fc (c : ℂ) : IsOpenMap (fc c) := by
  have han : AnalyticOnNhd ℂ (fc c) Set.univ := fun z _ => (differentiable_fc c).analyticAt z
  rcases han.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
  · exfalso
    have h0 := hw 0 (mem_univ _)
    have h1 := hw 1 (mem_univ _)
    simp [fc] at h0 h1
    rw [← h0] at h1
    simp at h1
  · exact fun s hs => h s (subset_univ _) hs

lemma isOpenMap_iterate_fc (c : ℂ) (n : ℕ) : IsOpenMap ((fc c)^[n]) := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp (isOpenMap_fc c)

lemma isBounded_preimage_fc (c : ℂ) {B : Set ℂ} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (fc c ⁻¹' B) := by
  obtain ⟨M, hM⟩ := (isBounded_iff_forall_norm_le).1 hB
  refine (isBounded_iff_forall_norm_le).2 ⟨M + ‖c‖ + 1, fun z hz => ?_⟩
  have h1 := hM _ hz
  have h2 := norm_fc_ge_norm_sq_sub_norm_c c z
  nlinarith [sq_nonneg (‖z‖ - 1)]

lemma isBounded_preimage_iterate_fc (c : ℂ) (n : ℕ) {B : Set ℂ} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded ((fc c)^[n] ⁻¹' B) := by
  induction n generalizing B with
  | zero => simpa using hB
  | succ n ih =>
    have : (fc c)^[n + 1] ⁻¹' B = fc c ⁻¹' ((fc c)^[n] ⁻¹' B) := by
      ext z; simp
    rw [this]
    exact isBounded_preimage_fc c (ih hB)

/-- **The components of the preimage under `f^n`.** `f^n` maps the component of
`(f^n)⁻¹ S` through `x` onto the component of `S` through `f^n x`. -/
theorem image_iterate_connectedComponentIn (c : ℂ) (n : ℕ) {S : Set ℂ} (hS : IsOpen S) {x : ℂ}
    (hx : (fc c)^[n] x ∈ S) :
    (fc c)^[n] '' connectedComponentIn ((fc c)^[n] ⁻¹' S) x =
      connectedComponentIn S ((fc c)^[n] x) :=
  image_connectedComponentIn_preimage (continuous_iterate_fc c n) (isOpenMap_iterate_fc c n)
    (fun _ hB => isBounded_preimage_iterate_fc c n hB) hS hx

/-! ## Puzzle bases, domains and pieces -/

/-- A puzzle base for `z² + c`: a level `ρ > 0` and a closed set `Γ` (the rays at `α`, with
`α`), forward invariant under `f`. -/
structure PuzzleBase (c : ℂ) where
  Γ : Set ℂ
  ρ : ℝ
  ρ_pos : 0 < ρ
  closed : IsClosed Γ
  inv : ∀ z ∈ Γ, fc c z ∈ Γ

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- The depth-`0` domain: the points of potential `< ρ` off the rays. -/
def base0 : Set ℂ := {w | green_function c w < B.ρ} \ B.Γ

/-- The depth-`n` domain: `f^{-n}` of the depth-`0` domain. -/
def domain (n : ℕ) : Set ℂ := (fc c)^[n] ⁻¹' B.base0

/-- The piece of depth `n` around `x`: the connected component of `x` in the depth-`n` domain. -/
def piece (n : ℕ) (x : ℂ) : Set ℂ := connectedComponentIn (B.domain n) x

lemma isOpen_base0 : IsOpen B.base0 :=
  (isOpen_lt (continuous_green_function c) continuous_const).sdiff B.closed

lemma isOpen_domain (n : ℕ) : IsOpen (B.domain n) :=
  B.isOpen_base0.preimage (continuous_iterate_fc c n)

lemma isOpen_piece (n : ℕ) (x : ℂ) : IsOpen (B.piece n x) :=
  (B.isOpen_domain n).connectedComponentIn

lemma domain_zero : B.domain 0 = B.base0 := by simp [domain]

lemma domain_succ (n : ℕ) : B.domain (n + 1) = fc c ⁻¹' B.domain n := by
  ext z; simp [domain]

lemma green_iterate (n : ℕ) (z : ℂ) : green_function c ((fc c)^[n] z) = 2 ^ n * green_function c z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, green_function_functional_eq]; ring

/-- The domains are nested. -/
lemma domain_succ_subset (n : ℕ) : B.domain (n + 1) ⊆ B.domain n := by
  induction n with
  | zero =>
    intro z hz
    rw [domain_succ, domain_zero] at hz
    rw [domain_zero]
    obtain ⟨hz1, hz2⟩ := hz
    refine ⟨?_, fun hzΓ => hz2 (B.inv z hzΓ)⟩
    have h1 : green_function c (fc c z) = 2 * green_function c z := green_function_functional_eq c z
    have := green_function_nonneg c z
    show green_function c z < B.ρ
    have hz1' : green_function c (fc c z) < B.ρ := hz1
    linarith
  | succ n ih =>
    intro z hz
    rw [domain_succ] at hz ⊢
    exact ih hz

lemma mem_piece_self {n : ℕ} {x : ℂ} (hx : x ∈ B.domain n) : x ∈ B.piece n x :=
  mem_connectedComponentIn hx

lemma piece_subset_domain (n : ℕ) (x : ℂ) : B.piece n x ⊆ B.domain n :=
  connectedComponentIn_subset _ _

/-- Two points of one piece have the same piece. -/
lemma piece_eq_of_mem {n : ℕ} {x y : ℂ} (hy : y ∈ B.piece n x) : B.piece n y = B.piece n x :=
  (connectedComponentIn_eq hy).symm

/-- **The pieces are nested**: `P_{n+1}(x) ⊆ P_n(x)`. -/
lemma piece_succ_subset {n : ℕ} {x : ℂ} (hx : x ∈ B.domain (n + 1)) :
    B.piece (n + 1) x ⊆ B.piece n x :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn (B.mem_piece_self hx)
    ((B.piece_subset_domain _ _).trans (B.domain_succ_subset n))

/-- **`f^n` maps a piece of depth `n` onto a piece of depth `0`.** -/
lemma image_piece_iterate {n : ℕ} {x : ℂ} (hx : x ∈ B.domain n) :
    (fc c)^[n] '' B.piece n x = B.piece 0 ((fc c)^[n] x) := by
  have := image_iterate_connectedComponentIn c n B.isOpen_base0 (x := x) hx
  unfold piece
  rw [B.domain_zero]
  exact this

/-- **`f` maps a piece of depth `n + 1` onto a piece of depth `n`.** -/
lemma image_piece_succ {n : ℕ} {x : ℂ} (hx : x ∈ B.domain (n + 1)) :
    fc c '' B.piece (n + 1) x = B.piece n (fc c x) := by
  rw [domain_succ] at hx
  unfold piece
  rw [domain_succ]
  exact image_connectedComponentIn_preimage (differentiable_fc c).continuous (isOpenMap_fc c)
    (fun _ hB => isBounded_preimage_fc c hB) (B.isOpen_domain n) hx

/-- A point of `K_c` lies in the depth-`n` domain as soon as `f^n x ∉ Γ`. -/
lemma mem_domain_of_mem_K {n : ℕ} {x : ℂ} (hK : x ∈ K c) (hΓ : (fc c)^[n] x ∉ B.Γ) :
    x ∈ B.domain n := by
  refine ⟨?_, hΓ⟩
  show green_function c ((fc c)^[n] x) < B.ρ
  rw [green_iterate, (green_function_eq_zero_iff_mem_K c x).2 hK]
  simpa using B.ρ_pos

/-- The depth-`n` domain lies in `{G < ρ / 2^n}`. -/
lemma green_lt_of_mem_domain {n : ℕ} {x : ℂ} (hx : x ∈ B.domain n) :
    green_function c x < B.ρ / 2 ^ n := by
  have h1 : green_function c ((fc c)^[n] x) < B.ρ := hx.1
  rw [green_iterate] at h1
  rw [lt_div_iff₀ (by positivity)]
  linarith

end PuzzleBase

/-! ## The ray graph at a fixed point -/

/-- **Rays at a fixed point** (the hypothesis of the conditional route of S3): finitely many
external rays, whose angles are permuted by doubling, all landing at a fixed point `α` of
`f`. For `c ∈ M` outside the main cardioid this is the Douady–Hubbard theorem on the rays
landing at the `α` fixed point (Milnor, *Dynamics in one complex variable*, Thm 18.? and §18;
Douady–Hubbard, *Étude dynamique des polynômes complexes*, exp. VIII). -/
structure RayData (c : ℂ) (ψ : ℂ → ℂ) where
  α : ℂ
  fixed : fc c α = α
  Θ : Finset ℚ
  nonempty : Θ.Nonempty
  land : ∀ θ ∈ Θ, Tendsto (extRay ψ (θ : ℝ)) (𝓝[>] 0) (𝓝 α)
  doubling : ∀ θ ∈ Θ, ∃ θ' ∈ Θ, ∃ m : ℤ, (θ' : ℝ) = 2 * θ + m

namespace RayData

variable {c : ℂ} {ψ : ℂ → ℂ} (d : RayData c ψ)

/-- The union of the closed rays of the angles in `Θ` (with their landing point `α`). -/
def Γ : Set ℂ := {d.α} ∪ ⋃ θ ∈ d.Θ, rayG ψ d.α (θ : ℝ) '' Ici 0

lemma green_landing (h : IsInvBottcher c ψ) {θ : ℚ} (hθ : θ ∈ d.Θ) :
    green_function c d.α = 0 := by
  have h1 : Tendsto (fun s => green_function c (extRay ψ (θ : ℝ) s)) (𝓝[>] 0)
      (𝓝 (green_function c d.α)) := ((continuous_green_function c).tendsto d.α).comp (d.land θ hθ)
  have h2 : Tendsto (fun s : ℝ => green_function c (extRay ψ (θ : ℝ) s)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h.green_extRay (θ : ℝ) (show (0 : ℝ) < s from hs)).symm
  exact tendsto_nhds_unique h1 h2

lemma green_rayG (h : IsInvBottcher c ψ) {θ : ℚ} (hθ : θ ∈ d.Θ) {s : ℝ} (hs : 0 ≤ s) :
    green_function c (rayG ψ d.α (θ : ℝ) s) = s := by
  rcases hs.eq_or_lt with rfl | hpos
  · rw [rayG_zero]
    exact d.green_landing h hθ
  · rw [rayG_of_ne _ _ _ hpos.ne', h.green_extRay (θ : ℝ) hpos]

lemma isClosed_rayG_image (h : IsInvBottcher c ψ) {θ : ℚ} (hθ : θ ∈ d.Θ) :
    IsClosed (rayG ψ d.α (θ : ℝ) '' Ici 0) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 hw
  choose s hs hsu using hu
  have hG : Tendsto (fun k => green_function c (u k)) atTop (𝓝 (green_function c w)) :=
    ((continuous_green_function c).tendsto w).comp hut
  have hsk : Tendsto s atTop (𝓝 (green_function c w)) := by
    refine hG.congr fun k => ?_
    rw [← hsu k]; exact d.green_rayG h hθ (hs k)
  have hs0 : green_function c w ∈ Ici (0 : ℝ) := ge_of_tendsto' hsk hs
  have hcont := (h.continuousOn_rayG (d.land θ hθ)) _ hs0
  have h1 : Tendsto (fun k => rayG ψ d.α (θ : ℝ) (s k)) atTop
      (𝓝 (rayG ψ d.α (θ : ℝ) (green_function c w))) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hsk, Eventually.of_forall hs⟩)
  have h2 : (fun k => rayG ψ d.α (θ : ℝ) (s k)) = u := funext hsu
  rw [h2] at h1
  exact ⟨_, hs0, tendsto_nhds_unique h1 hut⟩

lemma isClosed_Γ (h : IsInvBottcher c ψ) : IsClosed d.Γ := by
  refine isClosed_singleton.union ?_
  exact d.Θ.finite_toSet.isClosed_biUnion fun θ hθ => d.isClosed_rayG_image h hθ

lemma inv_Γ (h : IsInvBottcher c ψ) : ∀ z ∈ d.Γ, fc c z ∈ d.Γ := by
  rintro z (hz | hz)
  · rw [mem_singleton_iff] at hz
    subst hz
    exact Or.inl (by simpa using d.fixed)
  · simp only [mem_iUnion] at hz
    obtain ⟨θ, hθ, s, hs, rfl⟩ := hz
    right
    simp only [mem_iUnion]
    rcases (mem_Ici.1 hs).eq_or_lt' with rfl | hpos
    · rw [rayG_zero]
      obtain ⟨θ', hθ', -⟩ := d.doubling θ hθ
      exact ⟨θ', hθ', 0, mem_Ici.2 le_rfl, by rw [rayG_zero, d.fixed]⟩
    · obtain ⟨θ', hθ', m, hm⟩ := d.doubling θ hθ
      refine ⟨θ', hθ', 2 * s, mem_Ici.2 (by positivity), ?_⟩
      rw [rayG_of_ne _ _ _ (by positivity : 2 * s ≠ 0), rayG_of_ne _ _ _ hpos.ne']
      have := h.iterate_extRay (θ : ℝ) hpos 1 (θ' : ℝ) m (by simpa using hm)
      simpa using this.symm

/-- The puzzle base of a ray datum. -/
def toBase (h : IsInvBottcher c ψ) {ρ : ℝ} (hρ : 0 < ρ) : PuzzleBase c where
  Γ := d.Γ
  ρ := ρ
  ρ_pos := hρ
  closed := d.isClosed_Γ h
  inv := d.inv_Γ h

end RayData

/-- **Pull-back of the pieces** (stage S3, conditional route). Let `c ∈ M`, `ψ` an inverse
Böttcher coordinate with a ray datum `d` (the rays at a fixed point `α`), and `ρ > 0`. For the
puzzle pieces `P_n(x)` (components of `f^{-n}({G < ρ} ∖ Γ)`), every piece of depth `n + 1` is
open, contained in the piece of depth `n` around the same point, and is mapped by `f` onto the
piece of depth `n` around `f x` and by `f^{n+1}` onto the piece of depth `0` around `f^{n+1} x`. -/
theorem puzzle_pieces_pull_back {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ)
    {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {x : ℂ} (hx : x ∈ (d.toBase h hρ).domain (n + 1)) :
    IsOpen ((d.toBase h hρ).piece (n + 1) x) ∧
      (d.toBase h hρ).piece (n + 1) x ⊆ (d.toBase h hρ).piece n x ∧
      fc c '' (d.toBase h hρ).piece (n + 1) x = (d.toBase h hρ).piece n (fc c x) ∧
      (fc c)^[n + 1] '' (d.toBase h hρ).piece (n + 1) x =
        (d.toBase h hρ).piece 0 ((fc c)^[n + 1] x) :=
  ⟨(d.toBase h hρ).isOpen_piece _ _, (d.toBase h hρ).piece_succ_subset hx,
    (d.toBase h hρ).image_piece_succ hx, (d.toBase h hρ).image_piece_iterate hx⟩

end

end MLC.Quadratic

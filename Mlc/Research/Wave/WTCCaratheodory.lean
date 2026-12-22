import Mlc.Research.Wave.WTCDisc
/-!
# The Carathéodory pseudo-metric and the Schwarz lemma

This module formalizes §3 of Avila–Lyubich (arXiv:1005.4828, "Path holomorphic spaces, the
Carathéodory metric and the Schwarz Lemma"), the abstract mechanism behind the contraction of the
renormalization operator along hybrid classes.

* **`PathHol X`**: a path-holomorphic structure on `X`: a set of maps `ℂ → X`, of which only the
  restriction to the unit disc is meant (the holomorphic paths `𝔻 → X`), containing the constants
  and invariant under holomorphic reparametrizations `γ ↦ γ ∘ φ`, `φ : 𝔻 → 𝔻`.
* **`IsHolDisc P φ`**: `φ : X → ℂ` is a path-holomorphic function into the unit disc: it takes
  values of modulus `< 1` and its composition with every holomorphic path is holomorphic on `𝔻`.
* **`cara P x y`**: the Carathéodory pseudo-metric `d_X(x, y) = sup_φ d(φ x, φ y)` over the
  path-holomorphic functions `φ : X → 𝔻` (Avila–Lyubich (3.1)), with `d = ph` the
  pseudo-hyperbolic distance of `WTCDisc.lean`. It is a pseudo-metric with values in `[0, 1]`
  (`cara_nonneg`, `cara_self`, `cara_comm`, `cara_triangle`, `cara_le_one`).
* **`cara_map_le`** (Schwarz lemma, weak form, (3.3)): a path-holomorphic map `Φ : X → Y` does not
  increase the pseudo-metric, `d_Y(Φ x, Φ y) ≤ d_X(x, y)`.
* **`cara_map_le_mul`** (Schwarz lemma, strong form): a path-holomorphic map `Φ : Y → X` whose image
  has `d_X`-diameter at most `r < 1` is `r`-Lipschitz: `d_X(Φ y, Φ y') ≤ r d_Y(y, y')`. This is the
  combination of Lemma 3.2 ("small subsets have definitively stronger metrics") with the weak form,
  proved directly: normalize `φ ∘ Φ` by the disc automorphism that sends the image of `y` to `0`,
  divide by `r' > r` to obtain a path-holomorphic function into the disc on `Y`, and let `r' ↓ r`.
* **`domainStructure S`**: for a subset `S` of a complex normed space, the structure whose paths are
  the maps into `S` that are holomorphic on `𝔻` in the usual sense (the complex Banach manifold case
  of Avila–Lyubich). `cara_disc` is `d_𝔻 = d` ((3.2)): on the unit disc the Carathéodory
  pseudo-metric is the pseudo-hyperbolic distance, so the definition is not degenerate;
  `cara_inclusion_le` is the monotonicity of the Carathéodory metric under inclusion of domains.

Not proved: Carathéodory hyperbolicity of the hybrid leaves (that bounded path-holomorphic functions
separate points; Avila–Lyubich Theorem 4.2), the path-holomorphy of the renormalization operator
(Lemma 4.1), and the smallness estimate `diam_{ℋ_c(δ)} ℋ_c(ε) < γ` (Lemma 5.2). Those are statements
about hybrid classes, and need quasiconformal maps, which Mathlib does not have.
-/

namespace MLC.Research.WTC

open Metric Set Complex MLC.Research.ContractionModel

noncomputable section

/-- **A path-holomorphic structure on `X`** (Avila–Lyubich §3): a set of maps `ℂ → X` (only their
restriction to the unit disc is meant) that contains the constants and is invariant under
holomorphic reparametrizations of the disc. -/
structure PathHol (X : Type*) where
  paths : Set (ℂ → X)
  const : ∀ x : X, (fun _ => x) ∈ paths
  reparam : ∀ γ ∈ paths, ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ unitDisc →
    MapsTo φ unitDisc unitDisc → (γ ∘ φ) ∈ paths

variable {X Y : Type*}

/-- `φ : X → ℂ` is a path-holomorphic function into the unit disc. -/
def IsHolDisc (P : PathHol X) (φ : X → ℂ) : Prop :=
  (∀ x, ‖φ x‖ < 1) ∧ ∀ γ ∈ P.paths, DifferentiableOn ℂ (φ ∘ γ) unitDisc

theorem isHolDisc_zero (P : PathHol X) : IsHolDisc P (fun _ => 0) :=
  ⟨fun _ => by simp, fun _ _ => differentiableOn_const _⟩

theorem nonempty_holDisc (P : PathHol X) : Nonempty {φ : X → ℂ // IsHolDisc P φ} :=
  ⟨⟨fun _ => 0, isHolDisc_zero P⟩⟩

/-- **The Carathéodory pseudo-metric** `d_X(x, y) = sup_φ d(φ x, φ y)`. -/
def cara (P : PathHol X) (x y : X) : ℝ :=
  ⨆ φ : {φ : X → ℂ // IsHolDisc P φ}, ph (φ.1 x) (φ.1 y)

theorem bddAbove_cara (P : PathHol X) (x y : X) :
    BddAbove (range fun φ : {φ : X → ℂ // IsHolDisc P φ} => ph (φ.1 x) (φ.1 y)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact (ph_lt_one (φ.2.1 x) (φ.2.1 y)).le

theorem le_cara (P : PathHol X) {φ : X → ℂ} (hφ : IsHolDisc P φ) (x y : X) :
    ph (φ x) (φ y) ≤ cara P x y :=
  le_ciSup (f := fun φ : {φ : X → ℂ // IsHolDisc P φ} => ph (φ.1 x) (φ.1 y))
    (bddAbove_cara P x y) ⟨φ, hφ⟩

theorem cara_le (P : PathHol X) {x y : X} {r : ℝ}
    (h : ∀ φ : X → ℂ, IsHolDisc P φ → ph (φ x) (φ y) ≤ r) : cara P x y ≤ r := by
  have := nonempty_holDisc P
  exact ciSup_le fun φ => h φ.1 φ.2

theorem cara_nonneg (P : PathHol X) (x y : X) : 0 ≤ cara P x y :=
  (ph_nonneg _ _).trans (le_cara P (isHolDisc_zero P) x y)

theorem cara_self (P : PathHol X) (x : X) : cara P x x = 0 :=
  le_antisymm (cara_le P fun _ _ => by rw [ph_self]) (cara_nonneg P x x)

theorem cara_comm (P : PathHol X) (x y : X) : cara P x y = cara P y x := by
  refine le_antisymm (cara_le P fun φ hφ => ?_) (cara_le P fun φ hφ => ?_)
  · rw [ph_comm]
    exact le_cara P hφ y x
  · rw [ph_comm]
    exact le_cara P hφ x y

theorem cara_le_one (P : PathHol X) (x y : X) : cara P x y ≤ 1 :=
  cara_le P fun _ hφ => (ph_lt_one (hφ.1 x) (hφ.1 y)).le

/-- **The triangle inequality** for the Carathéodory pseudo-metric. -/
theorem cara_triangle (P : PathHol X) (x y z : X) :
    cara P x z ≤ cara P x y + cara P y z := by
  refine cara_le P fun φ hφ => ?_
  have h := ph_triangle (hφ.1 x) (hφ.1 y) (hφ.1 z)
  have h1 := le_cara P hφ x y
  have h2 := le_cara P hφ y z
  linarith

/-! ### The Schwarz lemma -/

/-- A map `Φ : X → Y` is path holomorphic if it carries holomorphic paths to holomorphic paths. -/
def PathHolMap (P : PathHol X) (Q : PathHol Y) (Φ : X → Y) : Prop :=
  ∀ γ ∈ P.paths, Φ ∘ γ ∈ Q.paths

theorem isHolDisc_comp {P : PathHol X} {Q : PathHol Y} {Φ : X → Y} (hΦ : PathHolMap P Q Φ)
    {ψ : Y → ℂ} (hψ : IsHolDisc Q ψ) : IsHolDisc P (ψ ∘ Φ) :=
  ⟨fun x => hψ.1 (Φ x), fun γ hγ => hψ.2 (Φ ∘ γ) (hΦ γ hγ)⟩

/-- **Schwarz lemma, weak form** (Avila–Lyubich (3.3)): a path-holomorphic map is weakly
contracting for the Carathéodory pseudo-metrics. -/
theorem cara_map_le {P : PathHol X} {Q : PathHol Y} {Φ : X → Y} (hΦ : PathHolMap P Q Φ)
    (x y : X) : cara Q (Φ x) (Φ y) ≤ cara P x y := by
  refine cara_le Q fun ψ hψ => ?_
  exact le_cara P (isHolDisc_comp hΦ hψ) x y

/-- If `s * c ≥ X` for every `s ∈ (r, 1)`, then `X ≤ r * c` (for `r < 1`, `c ≥ 0`). -/
theorem le_mul_of_forall_lt {X c r : ℝ} (hr : r < 1) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, r < s → s < 1 → X ≤ s * c) : X ≤ r * c := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := X - r * c with hδ
  have hδpos : 0 < δ := by linarith
  set t : ℝ := min ((1 - r) / 2) (δ / (2 * (c + 1))) with ht
  have ht0 : 0 < t := lt_min (by linarith) (by positivity)
  have ht1 : t ≤ (1 - r) / 2 := min_le_left _ _
  have ht2 : t ≤ δ / (2 * (c + 1)) := min_le_right _ _
  have h3 : t * (2 * (c + 1)) ≤ δ := by
    have := mul_le_mul_of_nonneg_right ht2 (by positivity : (0 : ℝ) ≤ 2 * (c + 1))
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hs := h (r + t) (by linarith) (by linarith)
  nlinarith

/-- **The normalization step of the strong Schwarz lemma.** If `φ` is path holomorphic into the disc
on `X`, `Φ : Y → X` is path holomorphic, `c` lies in the disc and the points `φ (Φ y)` are within
`ph`-distance `r` of `c`, then for every `s > r` the function `y ↦ mob c (φ (Φ y)) / s` is path
holomorphic into the disc on `Y`: the disc automorphism `mob c` moves `c` to `0` and the division
by `s` stretches the disc of radius `r` into the unit disc. -/
theorem isHolDisc_normalize {P : PathHol X} {Q : PathHol Y} {Φ : Y → X} (hΦ : PathHolMap Q P Φ)
    {φ : X → ℂ} (hφ : IsHolDisc P φ) {c : ℂ} (hcn : ‖c‖ < 1) {s r : ℝ} (hs0 : 0 < s)
    (hrs : r < s) (hnorm : ∀ y, ‖mob c (φ (Φ y))‖ ≤ r) :
    IsHolDisc Q (fun y => mob c (φ (Φ y)) / s) := by
  refine ⟨fun y => ?_, fun γ hγ => ?_⟩
  · show ‖mob c (φ (Φ y)) / s‖ < 1
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, div_lt_one hs0]
    exact lt_of_le_of_lt (hnorm y) hrs
  · have hφγ : DifferentiableOn ℂ (φ ∘ (Φ ∘ γ)) unitDisc := hφ.2 _ (hΦ γ hγ)
    have hmaps : MapsTo (φ ∘ (Φ ∘ γ)) unitDisc unitDisc := fun z _ =>
      mem_ball_zero_iff.mpr (hφ.1 _)
    have h2 : DifferentiableOn ℂ (mob c ∘ (φ ∘ (Φ ∘ γ))) unitDisc :=
      (differentiableOn_mob hcn).comp hφγ hmaps
    exact h2.div_const _

/-- **Schwarz lemma, strong form** (Avila–Lyubich, Lemma 3.2 and the strong form): a
path-holomorphic map `Φ : Y → X` whose image has `d_X`-diameter at most `r < 1` is strongly
contracting, `d_X(Φ y, Φ y') ≤ r · d_Y(y, y')`. -/
theorem cara_map_le_mul {P : PathHol X} {Q : PathHol Y} {Φ : Y → X} (hΦ : PathHolMap Q P Φ)
    {r : ℝ} (hr : r < 1) (hsmall : ∀ y y' : Y, cara P (Φ y) (Φ y') ≤ r) (y₀ y₁ : Y) :
    cara P (Φ y₀) (Φ y₁) ≤ r * cara Q y₀ y₁ := by
  have hr0 : 0 ≤ r := (cara_nonneg P (Φ y₀) (Φ y₀)).trans (hsmall y₀ y₀)
  refine le_mul_of_forall_lt hr (cara_nonneg Q y₀ y₁) fun s hrs hs1 => ?_
  have hs0 : 0 < s := lt_of_le_of_lt hr0 hrs
  refine cara_le P fun φ hφ => ?_
  set c : ℂ := φ (Φ y₀) with hc
  have hcn : ‖c‖ < 1 := hφ.1 _
  -- the normalization `ψ = mob c ∘ φ ∘ Φ / s`
  set ψ : Y → ℂ := fun y => mob c (φ (Φ y)) / s with hψdef
  have hψnorm : ∀ y, ‖mob c (φ (Φ y))‖ ≤ r := fun y => by
    have h1 : ph c (φ (Φ y)) ≤ cara P (Φ y₀) (Φ y) := le_cara P hφ _ _
    exact h1.trans (hsmall y₀ y)
  have hψ : IsHolDisc Q ψ := isHolDisc_normalize hΦ hφ hcn hs0 hrs hψnorm
  have h3 := le_cara Q hψ y₀ y₁
  have hψ0 : ψ y₀ = 0 := by simp [hψdef, mob, hc]
  have hψ1 : ph (ψ y₀) (ψ y₁) = ph c (φ (Φ y₁)) / s := by
    rw [hψ0, ph_zero_left]
    show ‖mob c (φ (Φ y₁)) / s‖ = _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    rfl
  rw [hψ1, div_le_iff₀ hs0] at h3
  show ph c (φ (Φ y₁)) ≤ s * cara Q y₀ y₁
  linarith

/-! ### Domains in complex normed spaces -/

/-- The path-holomorphic structure of a subset `S` of a complex normed space: the paths are the maps
into `S` that are holomorphic on the unit disc in the usual sense. -/
def domainStructure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Set E) :
    PathHol S where
  paths := {γ | DifferentiableOn ℂ (fun z => (γ z : E)) unitDisc}
  const _ := differentiableOn_const _
  reparam _ hγ _ hφ hmaps := hγ.comp hφ hmaps

section Domains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Monotonicity of the Carathéodory metric under inclusion**: if `S ⊆ S'` then
`d_{S'}(x, y) ≤ d_S(x, y)`; a corollary of the weak Schwarz lemma for the inclusion. -/
theorem cara_inclusion_le {S S' : Set E} (h : S ⊆ S') (x y : S) :
    cara (domainStructure S') (Set.inclusion h x) (Set.inclusion h y) ≤
      cara (domainStructure S) x y :=
  cara_map_le (fun _ hγ => hγ) x y

/-- **On the unit disc the Carathéodory pseudo-metric is the pseudo-hyperbolic distance**
(Avila–Lyubich (3.2)): the definition is not degenerate, and the Schwarz–Pick lemma is the
statement that no path-holomorphic function increases `ph`. -/
theorem cara_disc (x y : unitDisc) : cara (domainStructure unitDisc) x y = ph x y := by
  refine le_antisymm (cara_le _ fun φ hφ => ?_) ?_
  · classical
    set ι : ℂ → unitDisc := fun z => if h : z ∈ unitDisc then ⟨z, h⟩ else ⟨0, mem_ball_self one_pos⟩
      with hι
    have hιeq : ∀ (z : ℂ) (hz : z ∈ unitDisc), ι z = ⟨z, hz⟩ := fun z hz => dite_eq_left hz
    have hιpath : ι ∈ (domainStructure unitDisc).paths := by
      show DifferentiableOn ℂ (fun z => (ι z : ℂ)) unitDisc
      refine differentiableOn_id.congr fun z hz => ?_
      show ((ι z : unitDisc) : ℂ) = z
      rw [hιeq z hz]
    have hd : DifferentiableOn ℂ (φ ∘ ι) unitDisc := hφ.2 ι hιpath
    have hmaps : MapsTo (φ ∘ ι) unitDisc unitDisc := fun z _ => mem_ball_zero_iff.mpr (hφ.1 _)
    have hxι : ι x = x := hιeq _ x.2
    have hyι : ι y = y := hιeq _ y.2
    have h := ph_le_of_mapsTo hd hmaps (mem_ball_zero_iff.mp y.2) (mem_ball_zero_iff.mp x.2)
    simpa [Function.comp, hxι, hyι] using h
  · refine le_cara _ (φ := fun x : unitDisc => (x : ℂ)) ⟨fun x => mem_ball_zero_iff.mp x.2, ?_⟩ x y
    intro γ hγ
    exact hγ

end Domains

end

end MLC.Research.WTC

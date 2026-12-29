import MlcUnconditional.ExtensionLimits
import Mlc.Foundations.FWindSep

/-!
# When a quasiconformal map can be lifted many times

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "Markings and lifts". The idea is that of Thurston: homotopies are lifted. No code of Kurik, no result of Jaswal.

* `Htpy P γ₀ γ₁`: a homotopy of paths with fixed ends that avoids the set `P` except at the ends.
* `Htpy.lift`: such a homotopy lifts under `z ↦ z² + y`, if `y ∈ P` and the ends are not `y`.
* **`exists_lifts_of_paths`**: let `H` be a quasiconformal map that agrees with the conjugacy of the basins on `{G ≥ 1}` and is a conjugacy on the connected open sets `D 0 ∋ x`, `D 1`, …, `D (N - 1)`, which are mapped to each other. If `H` and its lift take the paths off the filled Julia set that end in these sets to homotopic paths, off the first `N` points of the critical orbit of `y`, then `H` can be lifted `N` times. With `qcConj_of_lifts` this gives a conjugacy.
-/

open Set Filter Topology MeasureTheory Complex NoWanderingDomains
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Quadratic MLC.Foundations.Wind

noncomputable section

/-- **Homotopies of paths** with fixed ends, off `P` except at the ends. -/
def Htpy (P : Set ℂ) (γ₀ γ₁ : 𝕀 → ℂ) : Prop :=
  ∃ F : C(𝕀 × 𝕀, ℂ), (∀ t, F (0, t) = γ₀ t) ∧ (∀ t, F (1, t) = γ₁ t) ∧ (∀ u, F (u, 0) = γ₀ 0) ∧ (∀ u, F (u, 1) = γ₀ 1) ∧ ∀ u t, t ≠ 0 → t ≠ 1 → F (u, t) ∉ P

/-- A continuous square root on a connected space is determined by one value. -/
lemma sqrt_unique {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, f x ^ 2 = g x ^ 2) (h0 : ∀ x, g x ≠ 0) {x₀ : X} (hx : f x₀ = g x₀) : f = g := by
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq hf.continuousOn hg.continuousOn (fun x _ => h x) (fun {x} _ => h0 x) with e | e
  · exact funext fun x => e (mem_univ x)
  · exfalso
    have h1 := e (mem_univ x₀)
    rw [hx, Pi.neg_apply] at h1
    exact h0 x₀ (self_eq_neg.1 h1)

/-- **The homotopy lifts.** `γ₀`, `γ₁` are lifts of the two paths with one beginning. -/
theorem Htpy.lift {P : Set ℂ} {y : ℂ} {δ₀ δ₁ γ₀ γ₁ : 𝕀 → ℂ} (h : Htpy P δ₀ δ₁) (hy : y ∈ P) (h0 : δ₀ 0 ≠ y) (h1 : δ₀ 1 ≠ y) (c₀ : Continuous γ₀) (c₁ : Continuous γ₁) (e₀ : ∀ t, fc y (γ₀ t) = δ₀ t) (e₁ : ∀ t, fc y (γ₁ t) = δ₁ t) (hs : γ₀ 0 = γ₁ 0) :
    Htpy (fc y ⁻¹' P) γ₀ γ₁ ∧ γ₀ 1 = γ₁ 1 := by
  obtain ⟨F, F0, F1, Fa, Fb, FP⟩ := h
  have hne : ∀ p, F p - y ≠ 0 := fun ⟨u, t⟩ => by
    rw [sub_ne_zero]
    by_cases ht0 : t = 0
    · rw [ht0, Fa]; exact h0
    by_cases ht1 : t = 1
    · rw [ht1, Fb]; exact h1
    exact fun e => FP u t ht0 ht1 (e ▸ hy)
  -- a square root on the square
  obtain ⟨Λ, hΛ⟩ := exists_continuous_log_square ⟨fun p => F p - y, by fun_prop⟩ hne
  set r : 𝕀 × 𝕀 → ℂ := fun p => exp (Λ p / 2) with hr
  have rc : Continuous r := by fun_prop
  have r2 : ∀ p, r p ^ 2 = F p - y := fun p => by
    rw [hr]; simp only
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Λ p / 2) = Λ p by push_cast; ring, hΛ]; rfl
  have g2 : ∀ {γ δ : 𝕀 → ℂ}, (∀ t, fc y (γ t) = δ t) → ∀ t, γ t ^ 2 = δ t - y := fun {γ δ} e t => by rw [← e, fc_eq]; ring
  have γ0ne : γ₀ 0 ≠ 0 := fun e => by have := g2 e₀ 0; rw [e, zero_pow two_ne_zero] at this; exact h0 (sub_eq_zero.1 this.symm)
  -- the sign
  obtain ⟨s, hs2, hs0⟩ : ∃ s : ℂ, s ^ 2 = 1 ∧ s * r (0, 0) = γ₀ 0 := by
    have hr0 : r (0, 0) ≠ 0 := exp_ne_zero _
    refine ⟨γ₀ 0 / r (0, 0), ?_, div_mul_cancel₀ _ hr0⟩
    rw [div_pow, r2, F0, ← g2 e₀, div_self (pow_ne_zero 2 γ0ne)]
  set R : C(𝕀 × 𝕀, ℂ) := ⟨fun p => s * r p, by fun_prop⟩ with hR
  have R2 : ∀ p, R p ^ 2 = F p - y := fun p => by show (s * r p) ^ 2 = _; rw [mul_pow, hs2, one_mul, r2]
  have Rne : ∀ p, R p ≠ 0 := fun p e => hne p (by rw [← R2, e, zero_pow two_ne_zero])
  have Rfc : ∀ p, fc y (R p) = F p := fun p => by rw [fc_eq, R2]; ring
  -- the four sides
  have q0 : (fun t => R (0, t)) = γ₀ := (sqrt_unique (x₀ := 0) c₀ (by fun_prop) (fun t => by rw [R2, F0, g2 e₀]) (fun t => Rne _) hs0.symm).symm
  have qa : ∀ u, R (u, 0) = γ₀ 0 := by
    have := sqrt_unique (X := 𝕀) (f := fun u => R (u, 0)) (g := fun _ => γ₀ 0) (x₀ := 0) (by fun_prop) continuous_const (fun u => by rw [R2, Fa, g2 e₀]) (fun _ => γ0ne) (congrFun q0 0)
    exact fun u => congrFun this u
  have γ1ne : γ₀ 1 ≠ 0 := fun e => by have := g2 e₀ 1; rw [e, zero_pow two_ne_zero] at this; exact h1 (sub_eq_zero.1 this.symm)
  have qb : ∀ u, R (u, 1) = γ₀ 1 := by
    have := sqrt_unique (X := 𝕀) (f := fun u => R (u, 1)) (g := fun _ => γ₀ 1) (x₀ := 0) (by fun_prop) continuous_const (fun u => by rw [R2, Fb, g2 e₀]) (fun _ => γ1ne) (congrFun q0 1)
    exact fun u => congrFun this u
  have q1 : (fun t => R (1, t)) = γ₁ := (sqrt_unique (x₀ := 0) c₁ (by fun_prop) (fun t => by rw [R2, F1, g2 e₁]) (fun t => Rne _) (by rw [← hs]; exact (qa 1).symm)).symm
  refine ⟨⟨R, fun t => congrFun q0 t, fun t => congrFun q1 t, qa, qb, fun u t ht0 ht1 hP => ?_⟩, ?_⟩
  · have h2 : fc y (R (u, t)) ∈ P := hP
    rw [Rfc] at h2; exact FP u t ht0 ht1 h2
  · rw [← qb 1]; exact congrFun q1 1

lemma Htpy.mono {P P' : Set ℂ} {γ₀ γ₁ : 𝕀 → ℂ} (h : Htpy P γ₀ γ₁) (hP : P' ⊆ P) : Htpy P' γ₀ γ₁ := by
  obtain ⟨F, a, b, c, d, e⟩ := h
  exact ⟨F, a, b, c, d, fun u t h0 h1 h' => e u t h0 h1 (hP h')⟩

lemma Htpy.refl {P : Set ℂ} {γ : 𝕀 → ℂ} (h : Continuous γ) (hP : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ P) : Htpy P γ γ :=
  ⟨⟨fun p => γ p.2, h.comp continuous_snd⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ t h0 h1 => hP t h0 h1⟩

lemma Htpy.trans {P : Set ℂ} {γ₀ γ₁ γ₂ : 𝕀 → ℂ} (h : Htpy P γ₀ γ₁) (h' : Htpy P γ₁ γ₂) : Htpy P γ₀ γ₂ := by
  obtain ⟨F, a, b, c, d, e⟩ := h
  obtain ⟨F', a', b', c', d', e'⟩ := h'
  have hb0 : γ₁ 0 = γ₀ 0 := by rw [← b, c]
  have hb1 : γ₁ 1 = γ₀ 1 := by rw [← b, d]
  let f : C(𝕀, ℂ) := ⟨γ₀, by have := F.continuous.comp (Continuous.prodMk_right (0 : 𝕀)); exact this.congr a⟩
  let g : C(𝕀, ℂ) := ⟨γ₁, by have := F.continuous.comp (Continuous.prodMk_right (1 : 𝕀)); exact this.congr b⟩
  let k : C(𝕀, ℂ) := ⟨γ₂, by have := F'.continuous.comp (Continuous.prodMk_right (1 : 𝕀)); exact this.congr b'⟩
  let G : ContinuousMap.Homotopy f g := ⟨F, a, b⟩
  let G' : ContinuousMap.Homotopy g k := ⟨F', a', b'⟩
  -- a property of the points of both homotopies holds for the composition
  have key : ∀ (t : 𝕀) (R : ℂ → Prop), (∀ u, R (F (u, t))) → (∀ u, R (F' (u, t))) → ∀ u, R ((G.trans G') (u, t)) := fun t R h1 h2 u => by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact h1 _
    · exact h2 _
  exact ⟨(G.trans G').toContinuousMap, fun t => (G.trans G').apply_zero t, fun t => (G.trans G').apply_one t, key 0 (· = γ₀ 0) c (fun u => (c' u).trans hb0), key 1 (· = γ₀ 1) d (fun u => (d' u).trans hb1), fun u t h0 h1 => key t (· ∉ P) (fun u => e u t h0 h1) (fun u => e' u t h0 h1) u⟩

lemma Htpy.ends {P : Set ℂ} {γ₀ γ₁ : 𝕀 → ℂ} (h : Htpy P γ₀ γ₁) : γ₀ 1 = γ₁ 1 := by
  obtain ⟨F, -, b, -, d, -⟩ := h
  rw [← b, d]

/-- The first `L` points of the orbit of the critical value. -/
def critOrb (y : ℂ) (L : ℕ) : Set ℂ := {z | ∃ j < L, z = (fc y)^[j] y}

lemma critOrb_subset (y : ℂ) (L : ℕ) : critOrb y L ⊆ fc y ⁻¹' critOrb y (L + 1) := by
  rintro z ⟨j, hj, rfl⟩
  exact ⟨j + 1, by omega, (Function.iterate_succ_apply' _ _ _).symm⟩

lemma continuous_iter_fc (x : ℂ) (n : ℕ) : Continuous (fc x)^[n] := by
  have : Continuous (fc x) := by
    have e : fc x = fun z => z ^ 2 + x := funext fun z => fc_eq x z
    rw [e]; fun_prop
  exact this.iterate n

lemma green_iter_ge {x z : ℂ} (hz : 1 ≤ green_function x z) (n : ℕ) : 1 ≤ green_function x ((fc x)^[n] z) := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [Function.iterate_succ_apply', green_function_functional_eq]; linarith

/-- **The lift that agrees with `B` far out.** -/
theorem exists_lift_far {x y : ℂ} (hx : x ∈ MandelbrotSet) {B H : ℂ → ℂ} (hBc : ContinuousOn B (K x)ᶜ) (hB : ∀ z ∉ K x, B (fc x z) = fc y (B z)) {Q : ℝ} (hH : IsQCGeometric H Q) (hxy : H x = y) (hHB : ∀ z, 1 ≤ green_function x z → H z = B z) :
    ∃ L : ℂ → ℂ, IsQCGeometric L Q ∧ (∀ z, fc y (L z) = H (fc x z)) ∧ ∀ z, 1 ≤ green_function x z → L z = B z := by
  obtain ⟨L, h1, h2, h3⟩ := exists_lift hH hxy
  have h1i := h1.2.1.isHomeomorph
  set A : Set ℂ := {z | 1 ≤ green_function x z} with hA
  have hAK : A ⊆ (K x)ᶜ := fun z hz hzK => by
    have h4 : 1 ≤ green_function x z := hz
    rw [(green_function_eq_zero_iff_mem_K x z).2 hzK] at h4; linarith
  have hsq : ∀ z ∈ A, B z ^ 2 = L z ^ 2 := fun z hz => by
    have h5 := h3 z
    rw [hHB (fc x z) (by rw [green_function_functional_eq]; have h4 : 1 ≤ green_function x z := hz; linarith), hB z (hAK hz), fc_eq, fc_eq, add_left_inj] at h5
    exact h5.symm
  have hne : ∀ z ∈ A, L z ≠ 0 := fun z hz e => hAK hz ((h1i.injective (e.trans h2.symm)) ▸ zero_mem_K hx)
  rcases (MLC.Waves.isPreconnected_superlevel hx one_pos).eq_or_eq_neg_of_sq_eq (hBc.mono hAK) h1i.continuous.continuousOn hsq (fun {z} hz => hne z hz) with e | e
  · exact ⟨L, h1, h3, fun z hz => (e hz).symm⟩
  · obtain ⟨b, hb, hb'⟩ := isQCAnalytic_of_isQCGeometric h1.1 h1
    refine ⟨fun z => -1 * L z + 0, isQCGeometric_of_isQCAnalytic h1.1 hb (isQCAnalytic_affine hb' (neg_ne_zero.2 one_ne_zero) 0), fun z => ?_, fun z hz => ?_⟩
    · rw [← h3, fc_eq, fc_eq]; ring
    · have h6 := e hz
      rw [h6, Pi.neg_apply]; ring

/-- A path off the filled Julia set from far out to a given point. -/
lemma exists_path_far {x a : ℂ} (ha : a ∉ K x) : ∃ γ : 𝕀 → ℂ, Continuous γ ∧ (∀ t, γ t ∉ K x) ∧ 1 ≤ green_function x (γ 0) ∧ γ 1 = a := by
  obtain ⟨b, hb⟩ : ∃ b, 1 ≤ green_function x b := by
    by_contra hno; push Not at hno
    exact NormedSpace.unbounded_univ ℝ ℂ ((MLC.Waves.isBounded_sublevel (c := x) 1).subset fun z _ => hno z)
  have hbK : b ∈ (K x)ᶜ := fun h => by
    rw [(green_function_eq_zero_iff_mem_K x b).2 h] at hb; linarith
  obtain ⟨γ, hγ⟩ := ((isOpen_compl_K x).isConnected_iff_isPathConnected.1 (isConnected_compl_K x)).joinedIn b hbK a ha
  exact ⟨γ, γ.continuous, hγ, by rw [γ.source]; exact hb, γ.target⟩

/-- **The criterion by paths.** `Hh` is the lift of `H`. If the two maps take the paths off the filled Julia set that end in one of the sets `D j` to homotopic paths, `H` can be lifted `N` times. -/
theorem exists_lifts_of_paths {x y : ℂ} (hx : x ∈ MandelbrotSet) (hint : interior (K x) = ∅) {B : ℂ → ℂ} (hBd : ContinuousOn B (K x)ᶜ) (hB : ∀ z ∉ K x, B (fc x z) = fc y (B z)) {Q : ℝ} {H Hh : ℂ → ℂ} (hH : IsQCGeometric H Q) (hHB : ∀ z, 1 ≤ green_function x z → H z = B z) (hxy : H x = y)
    (hhB : ∀ z, 1 ≤ green_function x z → Hh z = B z) (hhH : ∀ z, fc y (Hh z) = H (fc x z)) (hhc : Continuous Hh) {N : ℕ} {D : ℕ → Set ℂ} (Do : ∀ j < N, IsOpen (D j)) (Dc : ∀ j < N, IsPreconnected (D j)) (D0 : x ∈ D 0) (Dne : ∀ j < N, (D j).Nonempty) (Df : ∀ j, j + 1 < N → MapsTo (fc x) (D j) (D (j + 1)))
    (hD : ∀ j < N, ∀ z ∈ D j, H (fc x z) = fc y (H z) ∧ H z ≠ 0)
    (hpath : ∀ γ : 𝕀 → ℂ, Continuous γ → (∀ t, γ t ∉ K x) → 1 ≤ green_function x (γ 0) → (∃ j < N, γ 1 ∈ D j) → Htpy (critOrb y N) (Hh ∘ γ) (H ∘ γ)) :
    ∃ S : ℕ → ℂ → ℂ, S 0 = H ∧ ∀ i < N, S i x = y ∧ Continuous (S (i + 1)) ∧ (∀ z, fc y (S (i + 1) z) = S i (fc x z)) ∧ ∀ z, 1 ≤ green_function x z → S (i + 1) z = B z := by
  have hKf : ∀ z ∉ K x, fc x z ∉ K x := fun z hz hz' => by
    have h1 := lt_of_le_of_ne (green_function_nonneg x z) fun h => hz ((green_function_eq_zero_iff_mem_K x z).1 h.symm)
    have h2 := (green_function_eq_zero_iff_mem_K x _).2 hz'
    rw [green_function_functional_eq] at h2; linarith
  have hxK : x ∈ K x := (green_function_eq_zero_iff_mem_K x x).1 (by
    have h4 := green_function_functional_eq x 0
    rw [(green_function_eq_zero_iff_mem_K x 0).2 (zero_mem_K hx), mul_zero, fc_eq, zero_pow two_ne_zero, zero_add] at h4
    exact h4)
  have hge : ∀ z, 1 ≤ green_function x z → 1 ≤ green_function x (fc x z) := fun z hz => by rw [green_function_functional_eq]; linarith
  have hfc : Continuous (fc x) := by simpa using continuous_iter_fc x 1
  -- what is kept
  let Good : ℕ → (ℂ → ℂ) → Prop := fun i F => IsQCGeometric F Q ∧ (∀ z, 1 ≤ green_function x z → F z = B z) ∧ (∀ j, j + i < N → EqOn F H (D j)) ∧ ∀ γ : 𝕀 → ℂ, Continuous γ → (∀ t, γ t ∉ K x) → 1 ≤ green_function x (γ 0) → (∃ j, j + i < N ∧ γ 1 ∈ D j) → Htpy (critOrb y (N - i)) (F ∘ γ) (H ∘ γ)
  have hval : ∀ i F, i < N → Good i F → F x = y := fun i F hi hG => (hG.2.2.1 0 (by omega) D0).trans hxy
  have step : ∀ i F, i + 1 < N → Good i F → ∃ F', Good (i + 1) F' ∧ ∀ z, fc y (F' z) = F (fc x z) := fun i F hi hG => by
    have hFx := hval i F (by omega) hG
    obtain ⟨g1, g2, g3, g4⟩ := hG
    obtain ⟨L, l1, l2, l3⟩ := exists_lift_far hx hBd hB g1 hFx g2
    have Lc := l1.2.1.isHomeomorph.continuous
    have hb : ∀ γ : 𝕀 → ℂ, Continuous γ → (∀ t, γ t ∉ K x) → 1 ≤ green_function x (γ 0) → (∃ j, j + (i + 1) < N ∧ γ 1 ∈ D j) → Htpy (critOrb y (N - (i + 1))) (L ∘ γ) (H ∘ γ) := fun γ hγ hK h0 ⟨j, hj, h1⟩ => by
      have a1 := g4 (fc x ∘ γ) (hfc.comp hγ) (fun t => hKf _ (hK t)) (hge _ h0) ⟨j + 1, by omega, Df j (by omega) h1⟩
      have hyP : y ∈ critOrb y (N - i) := ⟨0, by omega, rfl⟩
      have hne : ∀ t, F (fc x (γ t)) ≠ y := fun t e => hKf _ (hK t) (by
        rw [g1.2.1.isHomeomorph.injective (e.trans hFx.symm)]; exact hxK)
      have a2 := a1.lift hyP (hne 0) (hne 1) (γ₀ := L ∘ γ) (γ₁ := Hh ∘ γ) (Lc.comp hγ) (hhc.comp hγ) (fun t => l2 _) (fun t => hhH _) (by
        show L (γ 0) = Hh (γ 0)
        rw [l3 _ h0, hhB _ h0])
      have a3 : Htpy (critOrb y (N - (i + 1))) (L ∘ γ) (Hh ∘ γ) := a2.1.mono (by
        have h4 : N - i = (N - (i + 1)) + 1 := by omega
        rw [h4]; exact critOrb_subset y _)
      have a4 := (hpath γ hγ hK h0 ⟨j, by omega, h1⟩).mono (P' := critOrb y (N - (i + 1))) fun z ⟨k, hk, e⟩ => ⟨k, by omega, e⟩
      exact a3.trans a4
    refine ⟨L, ⟨l1, l3, fun j hj => ?_, hb⟩, l2⟩
    -- the sign
    have hsq : ∀ z ∈ D j, L z ^ 2 = H z ^ 2 := fun z hz => by
      have b1 := l2 z
      rw [g3 (j + 1) (by omega) (Df j (by omega) hz), (hD j (by omega) z hz).1, fc_eq, fc_eq, add_left_inj] at b1
      exact b1
    obtain ⟨a, haD, haK⟩ : ∃ a ∈ D j, a ∉ K x := by
      by_contra hno; push Not at hno
      have b2 : D j ⊆ interior (K x) := interior_maximal hno (Do j (by omega))
      rw [hint] at b2
      exact (Dne j (by omega)).ne_empty (subset_empty_iff.1 b2)
    have haeq : L a = H a := by
      obtain ⟨γ, c1, c2, c3, c4⟩ := exists_path_far haK
      have := (hb γ c1 c2 c3 ⟨j, hj, c4 ▸ haD⟩).ends
      simpa [c4] using this
    rcases (Dc j (by omega)).eq_or_eq_neg_of_sq_eq Lc.continuousOn hH.2.1.isHomeomorph.continuous.continuousOn hsq (fun {z} hz => (hD j (by omega) z hz).2) with e | e
    · exact e
    · exfalso
      have b3 := e haD
      rw [haeq, Pi.neg_apply] at b3
      exact (hD j (by omega) a haD).2 (self_eq_neg.1 b3)
  -- the last lift needs only the value at the critical value
  have last : ∀ i F, i < N → Good i F → ∃ F', (i + 1 < N → Good (i + 1) F') ∧ Continuous F' ∧ (∀ z, fc y (F' z) = F (fc x z)) ∧ ∀ z, 1 ≤ green_function x z → F' z = B z := fun i F hi hG => by
    by_cases h : i + 1 < N
    · obtain ⟨F', h1, h2⟩ := step i F h hG
      exact ⟨F', fun _ => h1, h1.1.2.1.isHomeomorph.continuous, h2, h1.2.1⟩
    · obtain ⟨L, l1, l2, l3⟩ := exists_lift_far hx hBd hB hG.1 (hval i F hi hG) hG.2.1
      exact ⟨L, fun h' => absurd h' h, l1.2.1.isHomeomorph.continuous, l2, l3⟩
  have good0 : Good 0 H := ⟨hH, hHB, fun j _ => eqOn_refl _ _, fun γ hγ hK h0 ⟨j, hj, h1⟩ => Htpy.refl (hH.2.1.isHomeomorph.continuous.comp hγ) fun t _ _ ⟨k, hk, e⟩ => by
    -- the orbit of `y` is the image of the orbit of `x`
    have h5 : ∀ k < N, (fc x)^[k] x ∈ D k ∧ H ((fc x)^[k] x) = (fc y)^[k] y := fun k => by
      induction k with
      | zero => exact fun _ => ⟨D0, hxy⟩
      | succ k ih =>
        intro hk
        obtain ⟨a1, a2⟩ := ih (by omega)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', (hD k (by omega) _ a1).1, a2]
        exact ⟨Df k hk a1, rfl⟩
    have h6 : γ t = (fc x)^[k] x := hH.2.1.isHomeomorph.injective (e.trans (h5 k (by omega)).2.symm)
    have h7 : ∀ k, (fc x)^[k] x ∈ K x := fun k => by
      induction k with
      | zero => exact hxK
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        refine (green_function_eq_zero_iff_mem_K x _).1 ?_
        rw [green_function_functional_eq, (green_function_eq_zero_iff_mem_K x _).2 ih, mul_zero]
    exact hK t (h6 ▸ h7 k)⟩
  -- the sequence
  classical
  let next : ℕ → (ℂ → ℂ) → ℂ → ℂ := fun i F => if h : i < N ∧ Good i F then (last i F h.1 h.2).choose else F
  let S : ℕ → ℂ → ℂ := fun i => Nat.rec H (fun i F => next i F) i
  have hS : ∀ i, S (i + 1) = next i (S i) := fun i => rfl
  have hgood : ∀ i < N, Good i (S i) := fun i => by
    induction i with
    | zero => exact fun _ => good0
    | succ i ih =>
      intro hi
      have h2 : i < N ∧ Good i (S i) := ⟨by omega, ih (by omega)⟩
      rw [hS, show next i (S i) = (last i (S i) h2.1 h2.2).choose from dite_eq_left h2]
      exact (last i (S i) h2.1 h2.2).choose_spec.1 hi
  refine ⟨S, rfl, fun i hi => ?_⟩
  have h2 : i < N ∧ Good i (S i) := ⟨hi, hgood i hi⟩
  refine ⟨hval i _ hi h2.2, ?_⟩
  rw [hS, show next i (S i) = (last i (S i) h2.1 h2.2).choose from dite_eq_left h2]
  exact (last i (S i) h2.1 h2.2).choose_spec.2

end

end MLC.Qc

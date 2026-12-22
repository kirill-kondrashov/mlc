import Mlc.Foundations.FDynBottcher
import Mlc.Foundations.FWindLogLift
import Mlc.Foundations.FWindSep
import Mlc.Foundations.FRiemInverse
import Mlc.FilledJuliaConnected

/-!
# The Böttcher coordinate on the whole basin of infinity (`c ∈ M`)

For `c` in the Mandelbrot set the filled Julia set `K_c` is connected
(`filled_julia_set_connected_proved`), and its complement `Ω = ℂ ∖ K_c` is connected. This file
extends the Böttcher coordinate of `FDynBottcher` from a neighbourhood of `∞` to a conformal
isomorphism `Φ : Ω → {|w| > 1}` with `Φ (z² + c) = Φ z ^ 2`.

The only topological input is a holomorphic logarithm `ℓ` of `1 + c/z² = (z²+c)/z²` on `Ω`
(`exists_log_one_add_div_sq`). A loop `κ` in `Ω` winds `m = ind(κ, 0)` times around `0` and,
since `0`, `√-c` and `-√-c` all lie in the connected set `K_c ⊂ ℂ ∖ κ`, also `m` times around the
two roots of `z² + c`; hence `(z²+c)/z²` winds `m + m - 2m = 0` times around `0`
(`FWindLogLift`: zero winding along loops gives a logarithm). With `ℓ` in hand `Φ` is built from
the series of `FDynBottcher` with the principal logarithm replaced by `ℓ`.
-/

open Complex Filter Topology Metric Set
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

/-! ## The filled Julia set and its complement -/

lemma fc_eq (c z : ℂ) : fc c z = z ^ 2 + c := rfl

lemma fc_neg (c z : ℂ) : fc c (-z) = fc c z := by simp [fc]

/-- `K_c` is completely invariant: `z ∈ K_c ↔ f_c z ∈ K_c`. -/
lemma fc_mem_K_iff {c z : ℂ} : fc c z ∈ K c ↔ z ∈ K c := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max M ‖z‖, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      have := hM n
      rw [orbit_fc] at this
      exact this.trans (le_max_left _ _)
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => by rw [orbit_fc]; exact hM (n + 1)⟩

lemma neg_mem_K_iff {c z : ℂ} : -z ∈ K c ↔ z ∈ K c := by
  rw [← fc_mem_K_iff (z := -z), fc_neg, fc_mem_K_iff]

lemma norm_orbit_le_R_of_mem_K {c z : ℂ} (hz : z ∈ K c) (n : ℕ) : ‖orbit c z n‖ ≤ R c :=
  (mem_filled_julia_iff_orbit_le_escape_radius c z).mp hz n

lemma isOpen_compl_K (c : ℂ) : IsOpen (K c)ᶜ := (filled_julia_set_compact c).isClosed.isOpen_compl

lemma norm_le_R_of_mem_K {c z : ℂ} (hz : z ∈ K c) : ‖z‖ ≤ R c := by
  simpa using norm_orbit_le_R_of_mem_K hz 0

/-- A point outside `K_c` has an orbit that eventually leaves any given ball. -/
lemma exists_norm_orbit_gt {c z : ℂ} (hz : z ∉ K c) (B : ℝ) : ∃ n, B < ‖orbit c z n‖ := by
  by_contra h
  push Not at h
  exact hz ⟨B, h⟩

/-- **The complement of the filled Julia set is connected** (no hypothesis on `c`). A bounded
component of `ℂ ∖ K_c` would have its boundary in `K_c`, so by the maximum principle every
iterate `f_cⁿ` would be bounded by `R(c)` on it. -/
theorem isConnected_compl_K (c : ℂ) : IsConnected (K c)ᶜ := by
  have hKc := filled_julia_set_compact c
  have hKM : K c ⊆ closedBall 0 (R c) := fun z hz => by
    rw [mem_closedBall, dist_zero_right]; exact norm_le_R_of_mem_K hz
  have hR0 : 0 ≤ R c := by have := R_ge_two c; linarith
  set z₀ : ℂ := ((R c + 1 : ℝ) : ℂ) with hz₀
  have hz₀n : R c < ‖z₀‖ := by
    rw [hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hz₀K : z₀ ∈ (K c)ᶜ := fun h => by
    have := norm_le_R_of_mem_K h; linarith
  -- every point of `Ω` lies in the component of `z₀`
  have hall : ∀ z ∈ (K c)ᶜ, z ∈ connectedComponentIn (K c)ᶜ z₀ := by
    intro z hz
    set V := connectedComponentIn (K c)ᶜ z with hV
    have hVo : IsOpen V := (isOpen_compl_K c).connectedComponentIn
    have hunb : ¬ Bornology.IsBounded V := by
      intro hb
      have hfront : frontier V ⊆ K c := by
        intro p hp
        by_contra hpK
        have hcl : p ∈ closure V := frontier_subset_closure hp
        have := MLC.Foundations.Wind.closure_connectedComponentIn_compl_subset hKc.isClosed z hcl
        rcases this with h | h
        · exact (hVo.frontier_eq ▸ hp).2 (by simpa [hV] using h) |>.elim
        · exact hpK h
      have hz' : ∀ n, ‖orbit c z n‖ ≤ R c := fun n =>
        Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w => orbit c w n) hb
          ((differentiable_orbit c n).diffContOnCl) (fun p hp => norm_orbit_le_R_of_mem_K (hfront hp) n)
          (subset_closure (mem_connectedComponentIn hz))
      exact hz ((mem_filled_julia_iff_orbit_le_escape_radius c z).mpr hz')
    obtain ⟨w, hwV, hwn⟩ : ∃ w ∈ V, R c < ‖w‖ := by
      by_contra h; push Not at h
      exact hunb (isBounded_iff_forall_norm_le.mpr ⟨R c, h⟩)
    have h1 := MLC.Foundations.Wind.mem_connectedComponentIn_of_norm_gt hR0 hKM hz₀n hwn
    have e1 := connectedComponentIn_eq h1
    have e2 := connectedComponentIn_eq hwV
    rw [e1, ← e2]
    exact mem_connectedComponentIn hz
  have : (K c)ᶜ = connectedComponentIn (K c)ᶜ z₀ :=
    Subset.antisymm hall (connectedComponentIn_subset _ _)
  rw [this]
  exact isConnected_connectedComponentIn_iff.mpr hz₀K

lemma isConnected_norm_gt {r : ℝ} (hr : 0 ≤ r) : IsConnected {z : ℂ | r < ‖z‖} := by
  set z₁ : ℂ := ((r + 1 : ℝ) : ℂ) with hz₁
  have hz₁n : r < ‖z₁‖ := by
    rw [hz₁, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hset : {z : ℂ | r < ‖z‖} = (closedBall (0 : ℂ) r)ᶜ := by
    ext z; simp [mem_closedBall, not_le, dist_zero_right]
  have hz₁m : z₁ ∈ (closedBall (0 : ℂ) r)ᶜ := by rw [← hset]; exact hz₁n
  have : {z : ℂ | r < ‖z‖} = connectedComponentIn (closedBall (0 : ℂ) r)ᶜ z₁ := by
    refine Subset.antisymm (fun w hw => ?_) (hset ▸ connectedComponentIn_subset _ _)
    exact MLC.Foundations.Wind.mem_connectedComponentIn_of_norm_gt hr subset_rfl hz₁n hw
  rw [this]
  exact isConnected_connectedComponentIn_iff.mpr hz₁m

lemma isConnected_bottcherDom (c : ℂ) : IsConnected (bottcherDom c) :=
  isConnected_norm_gt (by have := R_ge_two c; linarith)

lemma bottcherDom_subset_compl_K (c : ℂ) : bottcherDom c ⊆ (K c)ᶜ := fun z hz hK => by
  have := norm_le_R_of_mem_K hK
  have hz' : R c < ‖z‖ := hz
  linarith

/-! ## The logarithm of `1 + c/z²` on the basin of infinity -/

lemma zero_mem_K {c : ℂ} (hc : c ∈ MandelbrotSet) : (0 : ℂ) ∈ K c := hc

lemma ne_zero_of_not_mem_K {c z : ℂ} (hc : c ∈ MandelbrotSet) (hz : z ∉ K c) : z ≠ 0 :=
  fun h => hz (h ▸ zero_mem_K hc)

lemma one_add_div_sq_ne_zero_of_not_mem_K {c z : ℂ} (hc : c ∈ MandelbrotSet) (hz : z ∉ K c) :
    1 + c / z ^ 2 ≠ 0 := by
  intro h
  have hz0 := ne_zero_of_not_mem_K hc hz
  have h2 : z ^ 2 + c = 0 := by
    have : (1 + c / z ^ 2) * z ^ 2 = 0 := by rw [h]; ring
    rw [add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hz0)] at this
    exact this
  exact hz (fc_mem_K_iff.mp (by rw [fc_eq, h2]; exact zero_mem_K hc))

/-- **Winding numbers around points of `K_c`**: the winding number of a loop in `ℂ ∖ K_c` is the
same around all points of the connected set `K_c`. -/
lemma windingNumber_eq_of_mem_K {c : ℂ} (hc : c ∈ MandelbrotSet) {κ : C(𝕀, ℂ)}
    (hκ : ∀ t, κ t ∈ (K c)ᶜ) (hl : κ 0 = κ 1) {x y : ℂ} (hx : x ∈ K c) (hy : y ∈ K c) :
    MLC.Foundations.Wind.windingNumber κ x = MLC.Foundations.Wind.windingNumber κ y :=
  MLC.Foundations.Wind.windingNumber_eq_of_isPreconnected κ hl
    (filled_julia_set_connected_proved hc).isPreconnected
    (fun _ hz t h => hκ t (h ▸ hz)) hx hy

/-- A loop `κ` in `ℂ ∖ K_c` is mapped by `z ↦ 1 + c/z²` to a loop of winding number `0` around
`0`: `(z²+c)/z²` winds as often as `z²+c = (z - a)(z + a)` (twice the winding of `κ` around `K_c`),
minus the winding of `z²` (twice that of `κ`). -/
theorem windingNumber_one_add_div_sq {c : ℂ} (hc : c ∈ MandelbrotSet) {κ q : C(𝕀, ℂ)}
    (hκ : ∀ t, κ t ∈ (K c)ᶜ) (hl : κ 0 = κ 1) (hq : ∀ t, q t = 1 + c / κ t ^ 2) :
    MLC.Foundations.Wind.windingNumber q 0 = 0 := by
  open MLC.Foundations.Wind in
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a ^ 2 = -c := IsAlgClosed.exists_pow_nat_eq (-c) two_pos
  have h0 : (0 : ℂ) ∈ K c := zero_mem_K hc
  have hapos : a ∈ K c := fc_mem_K_iff.mp (by
    have : fc c a = 0 := by rw [fc_eq, ha]; ring
    rw [this]; exact h0)
  have hneg : -a ∈ K c := neg_mem_K_iff.mpr hapos
  have hκ0 : ∀ t, κ t ≠ 0 := fun t h => hκ t (h ▸ h0)
  have hκa : ∀ t, κ t - a ≠ 0 := fun t h => hκ t (by rw [sub_eq_zero.mp h]; exact hapos)
  have hκb : ∀ t, κ t - -a ≠ 0 := fun t h => hκ t (by rw [sub_eq_zero.mp h]; exact hneg)
  have hq0 : ∀ t, q t ≠ 0 := fun t => by rw [hq]; exact one_add_div_sq_ne_zero_of_not_mem_K hc (hκ t)
  let κa : C(𝕀, ℂ) := subConst κ a
  let κb : C(𝕀, ℂ) := subConst κ (-a)
  let sq : C(𝕀, ℂ) := ⟨fun t => κ t * κ t, by fun_prop⟩
  let P : C(𝕀, ℂ) := ⟨fun t => (κ t - a) * (κ t - -a), by fun_prop⟩
  have hqloop : q 0 = q 1 := by rw [hq, hq, hl]
  have hPe : ∀ t, P t = q t * sq t := by
    intro t
    have := hκ0 t
    simp only [P, sq, ContinuousMap.coe_mk, hq]
    field_simp
    linear_combination -(ha)
  have e1 : windingNumber P 0 = windingNumber κa 0 + windingNumber κb 0 :=
    windingNumber_mul (fun t => rfl) hκa hκb (by simp [κa, hl]) (by simp [κb, hl])
  have e2 : windingNumber P 0 = windingNumber q 0 + windingNumber sq 0 :=
    windingNumber_mul hPe hq0 (fun t => mul_ne_zero (hκ0 t) (hκ0 t)) hqloop (by simp [sq, hl])
  have e3 : windingNumber sq 0 = windingNumber κ 0 + windingNumber κ 0 :=
    windingNumber_mul (fun t => rfl) hκ0 hκ0 hl hl
  have e4 : windingNumber κa 0 = windingNumber κ a :=
    windingNumber_congr (fun t => by simp [κa])
  have e5 : windingNumber κb 0 = windingNumber κ (-a) :=
    windingNumber_congr (fun t => by simp [κb])
  have e6 := windingNumber_eq_of_mem_K hc hκ hl hapos h0
  have e7 := windingNumber_eq_of_mem_K hc hκ hl hneg h0
  omega

lemma differentiableAt_one_add_div_sq {c z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ => 1 + c / w ^ 2) z := by
  have h2 : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) z := differentiableAt_id.pow 2
  have h3 := (differentiableAt_const (1 : ℂ)).add
    ((differentiableAt_const c).div h2 (pow_ne_zero 2 hz))
  exact h3

/-- **A holomorphic logarithm of `1 + c/z²` on the basin of infinity.** For `c ∈ M` there is a
holomorphic `ℓ` on `ℂ ∖ K_c` with `exp ℓ = 1 + c/z²` that is the principal logarithm
near `∞`. -/
theorem exists_log_one_add_div_sq {c : ℂ} (hc : c ∈ MandelbrotSet) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ (K c)ᶜ ∧ (∀ z ∈ (K c)ᶜ, exp (ℓ z) = 1 + c / z ^ 2) ∧
      ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2) := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => 1 + c / z ^ 2) (K c)ᶜ := fun z hz =>
    (differentiableAt_one_add_div_sq (ne_zero_of_not_mem_K hc hz)).differentiableWithinAt
  obtain ⟨L, hLd, hL⟩ := MLC.Foundations.Wind.exists_holomorphic_log_of_loops (isOpen_compl_K c)
    (isConnected_compl_K c) hdiff (fun z hz => one_add_div_sq_ne_zero_of_not_mem_K hc hz)
    (fun κ q hκ hl hq => windingNumber_one_add_div_sq hc hκ hl hq)
  -- normalise `L` so that it is the principal logarithm near infinity
  have : PreconnectedSpace (bottcherDom c) :=
    isPreconnected_iff_preconnectedSpace.mp (isConnected_bottcherDom c).isPreconnected
  have hsub := bottcherDom_subset_compl_K c
  have hslit : ∀ z ∈ bottcherDom c, 1 + c / z ^ 2 ∈ slitPlane := fun z hz =>
    one_add_div_sq_mem_slitPlane hz
  have hlogc : ContinuousOn (fun z : ℂ => Complex.log (1 + c / z ^ 2)) (bottcherDom c) :=
    fun z hz => ((differentiableAt_one_add_div_sq (ne_zero_of_mem_dom hz)).clog
      (hslit z hz)).continuousAt.continuousWithinAt
  obtain ⟨n, hn⟩ := MLC.Foundations.Wind.continuous_log_unique
    (X := bottcherDom c) (L₁ := fun z => L z) (L₂ := fun z => Complex.log (1 + c / (z : ℂ) ^ 2))
    ((hLd.continuousOn.mono hsub).domRestrict) hlogc.domRestrict
    (fun z => by
      rw [hL z (hsub z.2), Complex.exp_log (one_add_div_sq_ne_zero z.2)])
  refine ⟨fun z => L z - n * (2 * π * I), hLd.sub_const _, fun z hz => ?_, fun z hz => ?_⟩
  · rw [Complex.exp_sub, hL z hz, Complex.exp_int_mul_two_pi_mul_I, div_one]
  · have := hn ⟨z, hz⟩
    show L z - n * (2 * π * I) = _
    rw [this]; ring

/-! ## The global coordinate

Given a logarithm `ℓ` of `1 + c/z²` that is the principal one near `∞`, put
`Λ(z) = ∑ⱼ 2^{-(j+1)} ℓ(f^j z)`. To avoid convergence questions on compact sets of `ℂ ∖ K_c`, the
sum is computed by its partial sums `Epart n`, which freeze as soon as `f^n z` is in the domain of
`FDynBottcher`, where the tail is the already controlled series `bottcherExp`. -/

section Global

variable {c : ℂ} {ℓ : ℂ → ℂ}

/-- The sum of the first `n` terms with `ℓ`, plus the tail `2^{-n} S(f^n z)` computed by the
Böttcher series of `FDynBottcher`. -/
def Epart (c : ℂ) (ℓ : ℂ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  (∑ j ∈ Finset.range n, (1 / 2 : ℂ) ^ (j + 1) * ℓ (orbit c z j)) +
    (1 / 2 : ℂ) ^ n * bottcherExp c (orbit c z n)

open Classical in
/-- The exponent of the global coordinate: `Epart` at the first time `f^n z` is in the domain of
the local coordinate (`0` for points of `K_c`). -/
def Lam (c : ℂ) (ℓ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h : ∃ n, orbit c z n ∈ bottcherDom c then Epart c ℓ z (Nat.find h) else 0

/-- **The global Böttcher coordinate** attached to a logarithm `ℓ`. -/
def bottcherGlobal (c : ℂ) (ℓ : ℂ → ℂ) (z : ℂ) : ℂ := z * Complex.exp (Lam c ℓ z)

lemma orbit_mem_K_iff {c z : ℂ} (n : ℕ) : orbit c z n ∈ K c ↔ z ∈ K c := by
  induction n with
  | zero => simp
  | succ n ih => rw [orbit_succ, fc_mem_K_iff, ih]

lemma orbit_mem_dom_of_le {c z : ℂ} {n m : ℕ} (hn : orbit c z n ∈ bottcherDom c) (hnm : n ≤ m) :
    orbit c z m ∈ bottcherDom c := by
  induction m, hnm using Nat.le_induction with
  | base => exact hn
  | succ m _ ih => rw [orbit_succ]; exact fc_mem_dom ih

lemma exists_orbit_mem_dom {c z : ℂ} (hz : z ∉ K c) : ∃ n, orbit c z n ∈ bottcherDom c :=
  exists_norm_orbit_gt hz (R c)

lemma Epart_succ (hℓ : ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2)) {z : ℂ} {n : ℕ}
    (hn : orbit c z n ∈ bottcherDom c) : Epart c ℓ z (n + 1) = Epart c ℓ z n := by
  have h1 := bottcherExp_fc hn
  rw [← orbit_succ] at h1
  have h2 := hℓ _ hn
  unfold Epart
  rw [Finset.sum_range_succ, h1, h2]
  ring

lemma Epart_eq_of_le (hℓ : ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2)) {z : ℂ}
    {n m : ℕ} (hn : orbit c z n ∈ bottcherDom c) (hnm : n ≤ m) :
    Epart c ℓ z m = Epart c ℓ z n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [Epart_succ hℓ (orbit_mem_dom_of_le hn hm), ih]

lemma Lam_eq (hℓ : ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2)) {z : ℂ} {n : ℕ}
    (hn : orbit c z n ∈ bottcherDom c) : Lam c ℓ z = Epart c ℓ z n := by
  classical
  have h : ∃ n, orbit c z n ∈ bottcherDom c := ⟨n, hn⟩
  unfold Lam
  rw [dite_eq_left h]
  exact (Epart_eq_of_le hℓ (Nat.find_spec h) (Nat.find_min' h hn)).symm

lemma Lam_eq_bottcherExp (hℓ : ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2)) {z : ℂ}
    (hz : z ∈ bottcherDom c) : Lam c ℓ z = bottcherExp c z := by
  rw [Lam_eq hℓ (n := 0) hz]
  simp [Epart]

lemma bottcherGlobal_eq_bottcher (hℓ : ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2))
    {z : ℂ} (hz : z ∈ bottcherDom c) : bottcherGlobal c ℓ z = bottcher c z := by
  unfold bottcherGlobal bottcher
  rw [Lam_eq_bottcherExp hℓ hz]

lemma differentiableOn_Epart (hℓd : DifferentiableOn ℂ ℓ (K c)ᶜ) (n : ℕ) :
    DifferentiableOn ℂ (fun z => Epart c ℓ z n) {z | orbit c z n ∈ bottcherDom c} := by
  have hW : ∀ z ∈ {z | orbit c z n ∈ bottcherDom c}, z ∉ K c := fun z hz hK =>
    bottcherDom_subset_compl_K c hz ((orbit_mem_K_iff n).mpr hK)
  unfold Epart
  refine DifferentiableOn.add (DifferentiableOn.fun_sum fun j _ => ?_) ?_
  · refine DifferentiableOn.const_mul ?_ _
    exact hℓd.comp (differentiable_orbit c j).differentiableOn (fun z hz =>
      fun hK => hW z hz ((orbit_mem_K_iff j).mp hK))
  · exact DifferentiableOn.const_mul ((bottcherExp_differentiableOn c).comp
      (differentiable_orbit c n).differentiableOn (fun z hz => hz)) _

theorem Lam_differentiableOn (hℓ : ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2))
    (hℓd : DifferentiableOn ℂ ℓ (K c)ᶜ) : DifferentiableOn ℂ (Lam c ℓ) (K c)ᶜ := by
  intro z hz
  obtain ⟨n, hn⟩ := exists_orbit_mem_dom hz
  have hWo : IsOpen {w | orbit c w n ∈ bottcherDom c} :=
    (isOpen_bottcherDom c).preimage (continuous_orbit c n)
  have hd := (differentiableOn_Epart hℓd n).differentiableAt (hWo.mem_nhds hn)
  have hev : Lam c ℓ =ᶠ[𝓝 z] fun w => Epart c ℓ w n := by
    filter_upwards [hWo.mem_nhds hn] with w hw using Lam_eq hℓ hw
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

theorem bottcherGlobal_differentiableOn (hℓ : ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2))
    (hℓd : DifferentiableOn ℂ ℓ (K c)ᶜ) : DifferentiableOn ℂ (bottcherGlobal c ℓ) (K c)ᶜ :=
  differentiableOn_id.mul (Lam_differentiableOn hℓ hℓd).cexp

/-- The exponent satisfies `Λ(f z) = 2 Λ(z) - ℓ(z)`. -/
lemma Lam_fc (hℓ : ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2)) {z : ℂ}
    (hz : z ∉ K c) : Lam c ℓ (fc c z) = 2 * Lam c ℓ z - ℓ z := by
  obtain ⟨n, hn⟩ := exists_orbit_mem_dom hz
  have hn1 : orbit c z (n + 1) ∈ bottcherDom c := orbit_mem_dom_of_le hn (Nat.le_succ n)
  have hn' : orbit c (fc c z) n ∈ bottcherDom c := by rw [orbit_fc]; exact hn1
  rw [Lam_eq hℓ hn', Lam_eq hℓ hn1]
  unfold Epart
  simp only [orbit_fc]
  rw [Finset.sum_range_succ' _ n]
  have e : 2 * ∑ j ∈ Finset.range n, (1 / 2 : ℂ) ^ (j + 1 + 1) * ℓ (orbit c z (j + 1)) =
      ∑ j ∈ Finset.range n, (1 / 2 : ℂ) ^ (j + 1) * ℓ (orbit c z (j + 1)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [orbit_zero]
  linear_combination (-1 : ℂ) * e

end Global

/-- The three properties of `ℓ` used below: a holomorphic logarithm of `1 + c/z²` on `ℂ ∖ K_c`
that is the principal logarithm near `∞`. -/
structure IsBottcherLog (c : ℂ) (ℓ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ℓ (K c)ᶜ
  exp_eq : ∀ z ∈ (K c)ᶜ, Complex.exp (ℓ z) = 1 + c / z ^ 2
  eq_log : ∀ z ∈ bottcherDom c, ℓ z = Complex.log (1 + c / z ^ 2)

theorem exists_isBottcherLog {c : ℂ} (hc : c ∈ MandelbrotSet) : ∃ ℓ, IsBottcherLog c ℓ := by
  obtain ⟨ℓ, h1, h2, h3⟩ := exists_log_one_add_div_sq hc
  exact ⟨ℓ, ⟨h1, h2, h3⟩⟩

section Global

variable {c : ℂ} {ℓ : ℂ → ℂ}

/-- **The functional equation** on the whole basin of infinity. -/
theorem bottcherGlobal_fc (hc : c ∈ MandelbrotSet) (h : IsBottcherLog c ℓ) {z : ℂ} (hz : z ∉ K c) :
    bottcherGlobal c ℓ (fc c z) = bottcherGlobal c ℓ z ^ 2 := by
  have hz0 := ne_zero_of_not_mem_K hc hz
  have hg := one_add_div_sq_ne_zero_of_not_mem_K hc hz
  have e2 : Complex.exp (2 * Lam c ℓ z) = Complex.exp (Lam c ℓ z) ^ 2 := by
    rw [sq, ← Complex.exp_add]; ring_nf
  have hne2 : z ^ 2 + c ≠ 0 := by
    intro h2
    apply hg
    rw [show 1 + c / z ^ 2 = (z ^ 2 + c) / z ^ 2 by field_simp, h2, zero_div]
  unfold bottcherGlobal
  rw [Lam_fc h.eq_log hz, Complex.exp_sub, h.exp_eq z hz, e2, fc_eq]
  field_simp

lemma fc_mem_compl {c z : ℂ} (hz : z ∉ K c) : fc c z ∉ K c := fun h => hz (fc_mem_K_iff.mp h)

lemma bottcherGlobal_orbit (hc : c ∈ MandelbrotSet) (h : IsBottcherLog c ℓ) {z : ℂ} (hz : z ∉ K c)
    (n : ℕ) : bottcherGlobal c ℓ (orbit c z n) = bottcherGlobal c ℓ z ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : orbit c z n ∉ K c := fun hK => hz ((orbit_mem_K_iff n).mp hK)
    rw [orbit_succ, bottcherGlobal_fc hc h hmem, ih, ← pow_mul, pow_succ]

lemma bottcherGlobal_ne_zero (hc : c ∈ MandelbrotSet) {z : ℂ} (hz : z ∉ K c) :
    bottcherGlobal c ℓ z ≠ 0 :=
  mul_ne_zero (ne_zero_of_not_mem_K hc hz) (Complex.exp_ne_zero _)

/-- **The modulus of the global Böttcher coordinate is `exp` of the Green function.** -/
theorem log_norm_bottcherGlobal (hc : c ∈ MandelbrotSet) (h : IsBottcherLog c ℓ) {z : ℂ}
    (hz : z ∉ K c) : Real.log ‖bottcherGlobal c ℓ z‖ = green_function c z := by
  obtain ⟨n, hn⟩ := exists_orbit_mem_dom hz
  have h1 : Real.log ‖bottcherGlobal c ℓ (orbit c z n)‖ = green_function c (orbit c z n) := by
    rw [bottcherGlobal_eq_bottcher h.eq_log hn]; exact log_norm_bottcher hn
  rw [bottcherGlobal_orbit hc h hz n, green_function_iterate, norm_pow, Real.log_pow] at h1
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have : ((2 ^ n : ℕ) : ℝ) = 2 ^ n := by push_cast; ring
  rw [this] at h1
  exact mul_left_cancel₀ h2n h1

lemma one_lt_norm_bottcherGlobal (hc : c ∈ MandelbrotSet) (h : IsBottcherLog c ℓ) {z : ℂ}
    (hz : z ∉ K c) : 1 < ‖bottcherGlobal c ℓ z‖ := by
  have hpos : 0 < ‖bottcherGlobal c ℓ z‖ := norm_pos_iff.mpr (bottcherGlobal_ne_zero hc hz)
  have := (green_function_pos_iff_not_mem_K c z).mpr hz
  rw [← log_norm_bottcherGlobal hc h hz] at this
  exact (Real.log_pos_iff hpos.le).mp this

lemma orbit_neg_succ (c z : ℂ) (j : ℕ) : orbit c (-z) (j + 1) = orbit c z (j + 1) := by
  rw [← orbit_fc, fc_neg, orbit_fc]

lemma bottcherTerm_neg (c z : ℂ) (j : ℕ) : bottcherTerm c (-z) j = bottcherTerm c z j := by
  cases j with
  | zero => simp [bottcherTerm, orbit]
  | succ j => unfold bottcherTerm; rw [orbit_neg_succ]

lemma bottcher_neg (c z : ℂ) : bottcher c (-z) = -bottcher c z := by
  unfold bottcher bottcherExp
  simp only [bottcherTerm_neg]
  ring

lemma neg_mem_compl {z : ℂ} (hz : z ∉ K c) : -z ∉ K c := fun h => hz (neg_mem_K_iff.mp h)

/-- `Φ(-z) = -Φ(z)` on the whole basin: it holds near `∞` and both sides are holomorphic on the
connected set `ℂ ∖ K_c`. -/
theorem bottcherGlobal_neg (h : IsBottcherLog c ℓ) {z : ℂ} (hz : z ∉ K c) :
    bottcherGlobal c ℓ (-z) = -bottcherGlobal c ℓ z := by
  have hd := bottcherGlobal_differentiableOn h.eq_log h.diff
  have hU := isOpen_compl_K c
  have hf : DifferentiableOn ℂ (fun w => bottcherGlobal c ℓ (-w)) (K c)ᶜ :=
    hd.comp (Differentiable.neg differentiable_id).differentiableOn (fun w hw => neg_mem_compl hw)
  have hg : DifferentiableOn ℂ (fun w => -bottcherGlobal c ℓ w) (K c)ᶜ := hd.neg
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℂ, R c < ‖z₁‖ :=
    ⟨((R c + 1 : ℝ) : ℂ), by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := R_ge_two c; linarith)]
      linarith⟩
  have hz₁K := bottcherDom_subset_compl_K c hz₁
  have hev : (fun w => bottcherGlobal c ℓ (-w)) =ᶠ[𝓝 z₁] fun w => -bottcherGlobal c ℓ w := by
    filter_upwards [(isOpen_bottcherDom c).mem_nhds hz₁] with w hw
    have hw' : -w ∈ bottcherDom c := by simpa [bottcherDom] using hw
    rw [bottcherGlobal_eq_bottcher h.eq_log hw', bottcherGlobal_eq_bottcher h.eq_log hw,
      bottcher_neg]
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (isConnected_compl_K c).isPreconnected hz₁K hev hz

end Global

lemma orbit_orbit (c z : ℂ) (n k : ℕ) : orbit c (orbit c z n) k = orbit c z (k + n) :=
  (Function.iterate_add_apply (fc c) k n z).symm

lemma R_le_big (c : ℂ) : R c ≤ 48 * (1 + ‖c‖) := by
  have := R_le_two_mul c
  nlinarith [norm_nonneg c]

/-- Far out, the orbit of an escaping point stays beyond any radius `B ≥ R(c)` once it is there. -/
lemma exists_orbit_far {c z : ℂ} (hz : z ∉ K c) {B : ℝ} (hB : R c ≤ B) :
    ∃ n, ∀ m, n ≤ m → B < ‖orbit c z m‖ := by
  obtain ⟨n, hn⟩ := exists_norm_orbit_gt hz B
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 := norm_orbit_ge_of_norm_ge_R c (orbit c z n) k (lt_of_le_of_lt hB hn)
  rw [orbit_orbit] at h1
  exact lt_of_lt_of_le hn h1

section Global

variable {c : ℂ} {ℓ : ℂ → ℂ}

/-- **Injectivity of the global Böttcher coordinate.** -/
theorem bottcherGlobal_injOn (hc : c ∈ MandelbrotSet) (h : IsBottcherLog c ℓ) :
    Set.InjOn (bottcherGlobal c ℓ) (K c)ᶜ := by
  have key : ∀ N : ℕ, ∀ z z' : ℂ, z ∉ K c → z' ∉ K c →
      bottcherGlobal c ℓ z = bottcherGlobal c ℓ z' → orbit c z N = orbit c z' N → z = z' := by
    intro N
    induction N with
    | zero => intro z z' _ _ _ ho; simpa using ho
    | succ N ih =>
      intro z z' hz hz' hΦ ho
      have ho' : orbit c (fc c z) N = orbit c (fc c z') N := by
        rw [orbit_fc, orbit_fc]; exact ho
      have hΦ' : bottcherGlobal c ℓ (fc c z) = bottcherGlobal c ℓ (fc c z') := by
        rw [bottcherGlobal_fc hc h hz, bottcherGlobal_fc hc h hz', hΦ]
      have h1 := ih _ _ (fc_mem_compl hz) (fc_mem_compl hz') hΦ' ho'
      rw [fc_eq, fc_eq] at h1
      have h2 : z ^ 2 = z' ^ 2 := by linear_combination h1
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
      · exact h3
      · exfalso
        rw [h3, bottcherGlobal_neg h hz'] at hΦ
        have h0 : bottcherGlobal c ℓ z' = 0 := by linear_combination (-1 / 2 : ℂ) * hΦ
        exact bottcherGlobal_ne_zero hc hz' h0
  intro z hz z' hz' hΦ
  obtain ⟨n₁, hn₁⟩ := exists_orbit_far hz (R_le_big c)
  obtain ⟨n₂, hn₂⟩ := exists_orbit_far hz' (R_le_big c)
  set N := max n₁ n₂
  have h1 := hn₁ N (le_max_left _ _)
  have h2 := hn₂ N (le_max_right _ _)
  have hd : ∀ w : ℂ, 48 * (1 + ‖c‖) < ‖w‖ → w ∈ bottcherDom c := fun w hw =>
    lt_of_le_of_lt (R_le_big c) hw
  refine key N z z' hz hz' hΦ ?_
  refine bottcher_injOn c h1 h2 ?_
  rw [← bottcherGlobal_eq_bottcher h.eq_log (hd _ h1), ← bottcherGlobal_eq_bottcher h.eq_log (hd _ h2),
    bottcherGlobal_orbit hc h hz, bottcherGlobal_orbit hc h hz', hΦ]

/-- A bound on the norm in terms of the Green function. -/
lemma norm_le_of_green_le (c : ℂ) {B : ℝ} {z : ℂ} (hG : green_function c z ≤ B) :
    ‖z‖ ≤ max (48 * (1 + ‖c‖)) (Real.exp B + 1) := by
  by_cases hz : 48 * (1 + ‖c‖) < ‖z‖
  · refine le_trans ?_ (le_max_right _ _)
    have hzd : z ∈ bottcherDom c := lt_of_le_of_lt (R_le_big c) hz
    have hz0 : z ≠ 0 := ne_zero_of_mem_dom hzd
    have hb0 : bottcher c z ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
    have hbpos : 0 < ‖bottcher c z‖ := norm_pos_iff.mpr hb0
    have h1 : ‖bottcher c z‖ ≤ Real.exp B := by
      rw [← Real.log_le_iff_le_exp hbpos, log_norm_bottcher hzd]; exact hG
    have h2 := norm_bottcher_sub_le hzd
    have hzpos : 0 < ‖z‖ := lt_trans (by positivity) hz
    have h3 : 3 * ‖c‖ / ‖z‖ ≤ 1 := by
      rw [div_le_one hzpos]; nlinarith [norm_nonneg c]
    have h4 : ‖z‖ ≤ ‖bottcher c z‖ + ‖bottcher c z - z‖ := by
      calc ‖z‖ = ‖bottcher c z - (bottcher c z - z)‖ := by ring_nf
        _ ≤ ‖bottcher c z‖ + ‖bottcher c z - z‖ := norm_sub_le _ _
    linarith
  · exact le_trans (not_lt.mp hz) (le_max_left _ _)

lemma isCompact_green_band (c : ℂ) {α β : ℝ} :
    IsCompact {z : ℂ | α ≤ green_function c z ∧ green_function c z ≤ β} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const (continuous_green_function c)).inter
      (isClosed_le (continuous_green_function c) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ))
      (r := max (48 * (1 + ‖c‖)) (Real.exp β + 1))).subset fun z hz => ?_
    rw [mem_closedBall, dist_zero_right]
    exact norm_le_of_green_le c hz.2

/-- **Surjectivity**: `Φ` maps `ℂ ∖ K_c` onto the exterior of the unit disc. The image is open
(open mapping theorem), and closed in `{|w| > 1}` since `Φ` is proper there (the Green function
is continuous and tends to `∞` at `∞`). -/
theorem bottcherGlobal_surjOn (hc : c ∈ MandelbrotSet) (h : IsBottcherLog c ℓ) :
    Set.SurjOn (bottcherGlobal c ℓ) (K c)ᶜ {w : ℂ | 1 < ‖w‖} := by
  set Φ := bottcherGlobal c ℓ with hΦ
  have hdiff : DifferentiableOn ℂ Φ (K c)ᶜ := bottcherGlobal_differentiableOn h.eq_log h.diff
  have hinj := bottcherGlobal_injOn hc h
  have hopenU := isOpen_compl_K c
  -- two distinct points of the basin
  have hpt : ∀ r : ℝ, R c < r → ((r : ℝ) : ℂ) ∉ K c := fun r hr hK => by
    have := norm_le_R_of_mem_K hK
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by have := R_ge_two c; linarith)] at this
    linarith
  have hz1 := hpt (R c + 1) (by linarith)
  have hz2 := hpt (R c + 2) (by linarith)
  have hS : IsOpen (Φ '' (K c)ᶜ) := by
    rcases (hdiff.analyticOnNhd hopenU).is_constant_or_isOpen
      (isConnected_compl_K c).isPreconnected with ⟨w, hw⟩ | hopen
    · exfalso
      have e := hinj hz1 hz2 ((hw _ hz1).trans (hw _ hz2).symm)
      have := congrArg Complex.re e
      simp at this
    · exact hopen _ subset_rfl hopenU
  have hne : ({w : ℂ | 1 < ‖w‖} ∩ Φ '' (K c)ᶜ).Nonempty :=
    ⟨Φ _, one_lt_norm_bottcherGlobal hc h hz1, _, hz1, rfl⟩
  refine (isConnected_norm_gt (r := 1) zero_le_one).isPreconnected.subset_of_closure_inter_subset
    hS hne ?_
  rintro w ⟨hwc, hw1⟩
  simp only [mem_ofPred_eq] at hw1
  -- a compact band of the Green function containing the preimages near `w`
  set a : ℝ := (1 + ‖w‖) / 2 with ha
  set b : ℝ := ‖w‖ + 1 with hb
  have ha1 : 1 < a := by rw [ha]; linarith
  have hab : a < ‖w‖ := by rw [ha]; linarith
  have hwb : ‖w‖ < b := by rw [hb]; linarith
  set A : Set ℂ := {z | Real.log a ≤ green_function c z ∧ green_function c z ≤ Real.log b} with hA
  have hAc : IsCompact A := isCompact_green_band c
  have hAU : A ⊆ (K c)ᶜ := fun z hz hK => by
    have := (green_function_eq_zero_iff_mem_K c z).mpr hK
    have hl := Real.log_pos ha1
    linarith [hz.1]
  have hcomp : IsCompact (Φ '' A) := hAc.image_of_continuousOn (hdiff.continuousOn.mono hAU)
  have hN : {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} ∈ 𝓝 w :=
    (isOpen_lt continuous_const continuous_norm |>.inter (isOpen_lt continuous_norm continuous_const)
      |>.mem_nhds ⟨hab, hwb⟩)
  have hw : w ∈ closure (Φ '' (K c)ᶜ ∩ {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b}) := by
    rw [mem_closure_iff_nhds]
    intro V hV
    have hVN := Filter.inter_mem hV hN
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := mem_closure_iff_nhds.mp hwc _ hVN
    exact ⟨u, hu1, hu3, hu2⟩
  have hsub : Φ '' (K c)ᶜ ∩ {u : ℂ | a < ‖u‖ ∧ ‖u‖ < b} ⊆ Φ '' A := by
    rintro _ ⟨⟨z, hz, rfl⟩, h1, h2⟩
    refine ⟨z, ?_, rfl⟩
    have hl := log_norm_bottcherGlobal hc h hz
    have hpos : 0 < ‖Φ z‖ := lt_trans (by linarith) h1
    exact ⟨by rw [← hl]; exact Real.log_le_log (by linarith) h1.le,
      by rw [← hl]; exact Real.log_le_log hpos h2.le⟩
  have hwA : w ∈ Φ '' A := hcomp.isClosed.closure_subset_iff.mpr hsub hw
  obtain ⟨z, hzA, hzw⟩ := hwA
  exact ⟨z, hAU hzA, hzw⟩

end Global

/-! ## The theorem -/

section Main

variable {c : ℂ} {ℓ : ℂ → ℂ}

/-- **Uniqueness**: a holomorphic `Ψ` on the basin of infinity with `Ψ (f z) = Ψ z ^ 2` and
`Ψ z / z → 1` at `∞` is the global Böttcher coordinate. -/
theorem bottcherGlobal_unique (h : IsBottcherLog c ℓ) {Ψ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Ψ (K c)ᶜ) (hfun : ∀ z ∈ (K c)ᶜ, Ψ (fc c z) = Ψ z ^ 2)
    (hasymp : ∀ ε : ℝ, 0 < ε → ∃ R' : ℝ, ∀ z : ℂ, R' < ‖z‖ → ‖Ψ z / z - 1‖ < ε) :
    Set.EqOn Ψ (bottcherGlobal c ℓ) (K c)ᶜ := by
  obtain ⟨R₂, hR₂⟩ := bottcher_unique c (R₁ := R c)
    (fun z hz => hfun z (bottcherDom_subset_compl_K c hz)) hasymp
  set R₃ : ℝ := max R₂ (R c) with hR₃
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℂ, R₃ < ‖z₁‖ :=
    ⟨((|R₃| + 1 : ℝ) : ℂ), by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith [le_abs_self R₃]⟩
  have hz₁d : z₁ ∈ bottcherDom c := lt_of_le_of_lt (le_max_right _ _) hz₁
  have hU := isOpen_compl_K c
  have hev : Ψ =ᶠ[𝓝 z₁] bottcherGlobal c ℓ := by
    have hopen : IsOpen {z : ℂ | R₃ < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hz₁] with w hw
    have hwd : w ∈ bottcherDom c := lt_of_le_of_lt (le_max_right _ _) hw
    rw [hR₂ w (lt_of_le_of_lt (le_max_left _ _) hw), bottcherGlobal_eq_bottcher h.eq_log hwd]
  exact (hd.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    ((bottcherGlobal_differentiableOn h.eq_log h.diff).analyticOnNhd hU)
    (isConnected_compl_K c).isPreconnected (bottcherDom_subset_compl_K c hz₁d) hev

/-- **Böttcher's theorem on the basin of infinity.** For `c` in the Mandelbrot set the Böttcher
coordinate extends from a neighbourhood of `∞` to a conformal isomorphism of `ℂ ∖ K_c` onto the
exterior of the unit disc,
* `Φ (z² + c) = Φ z ^ 2`;
* `log |Φ z| = G_c z`, the Green function of `K_c`;
* `|Φ z - z| ≤ 3|c|/|z|` for `|z| > R(c)` (so `Φ z / z → 1` at `∞`);
* it is the only holomorphic function on `ℂ ∖ K_c` with the functional equation and
  `Φ z / z → 1`;
* its inverse `ψ` is holomorphic on `{|w| > 1}`.

This is the topological core of the theory of external rays and the Yoccoz puzzle (Douady–Hubbard,
Milnor, *Dynamics in one complex variable*, Thm. 9.5 for `c ∈ M`). -/
theorem bottcher_global_theorem {c : ℂ} (hc : c ∈ MandelbrotSet) :
    ∃ Φ : ℂ → ℂ,
      DifferentiableOn ℂ Φ (K c)ᶜ ∧ Set.InjOn Φ (K c)ᶜ ∧ Φ '' (K c)ᶜ = {w | 1 < ‖w‖} ∧
      (∀ z ∈ (K c)ᶜ, Φ (fc c z) = Φ z ^ 2) ∧
      (∀ z ∈ (K c)ᶜ, Real.log ‖Φ z‖ = green_function c z) ∧
      (∀ z : ℂ, R c < ‖z‖ → ‖Φ z - z‖ ≤ 3 * ‖c‖ / ‖z‖) ∧
      (∀ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (K c)ᶜ → (∀ z ∈ (K c)ᶜ, Ψ (fc c z) = Ψ z ^ 2) →
        (∀ ε : ℝ, 0 < ε → ∃ R' : ℝ, ∀ z : ℂ, R' < ‖z‖ → ‖Ψ z / z - 1‖ < ε) →
        Set.EqOn Ψ Φ (K c)ᶜ) ∧
      ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ {w | 1 < ‖w‖} ∧
        (∀ w : ℂ, 1 < ‖w‖ → ψ w ∉ K c ∧ Φ (ψ w) = w) ∧ (∀ z ∈ (K c)ᶜ, ψ (Φ z) = z) := by
  obtain ⟨ℓ, hℓ⟩ := exists_isBottcherLog hc
  have hdiff := bottcherGlobal_differentiableOn hℓ.eq_log hℓ.diff
  have hinj := bottcherGlobal_injOn hc hℓ
  have hsurj := bottcherGlobal_surjOn hc hℓ
  have himg : bottcherGlobal c ℓ '' (K c)ᶜ = {w | 1 < ‖w‖} :=
    Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact one_lt_norm_bottcherGlobal hc hℓ hz) hsurj
  refine ⟨bottcherGlobal c ℓ, hdiff, hinj, himg, fun z hz => bottcherGlobal_fc hc hℓ hz,
    fun z hz => log_norm_bottcherGlobal hc hℓ hz, fun z hz => ?_, fun Ψ hd hfun hasymp =>
    bottcherGlobal_unique hℓ hd hfun hasymp, ?_⟩
  · rw [bottcherGlobal_eq_bottcher hℓ.eq_log hz]; exact norm_bottcher_sub_le hz
  · refine ⟨Function.invFunOn (bottcherGlobal c ℓ) (K c)ᶜ, ?_, fun w hw => ?_, fun z hz => ?_⟩
    · rw [← himg]
      exact MLC.Foundations.Riem.differentiableOn_invFunOn (isOpen_compl_K c) hdiff hinj
    · have hw' : w ∈ bottcherGlobal c ℓ '' (K c)ᶜ := by rw [himg]; exact hw
      exact ⟨Function.invFunOn_mem hw', Function.invFunOn_eq hw'⟩
    · exact hinj.leftInvOn_invFunOn hz

end Main

end

end MLC.Quadratic

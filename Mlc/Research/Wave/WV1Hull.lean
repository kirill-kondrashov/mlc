import Mlc.Research.VirtualShrinking

/-!
# The virtual hull is full when the filled Julia set has empty interior

A virtual Julia set of Problem 4.4 (Dudko, arXiv:2512.24171, §4.5) is a connected hull in `K_c` of a
Cantor small Julia set together with finitely many first returns of the critical orbit
(`VirtualJuliaNest.carrier`). The width of such an object in the framework of pseudo-quadratic-like
maps (Kahn–Kapiamba–Lyubich, arXiv:2606.27272, §2.1) is the width of `U ∖ K` for a *compact
connected full* set `K`. This module proves that the hulls of `VirtualJuliaNest` are full whenever
the filled Julia set has empty interior, which is the case at every parameter without attracting or
parabolic cycle and without Siegel disk.

* **`K_polynomially_convex`**: a bounded open set whose frontier lies in `K_c` lies in `K_c` (the
  maximum modulus principle applied to the iterates of `f_c`).
* **`isConnected_compl_of_subset_K`**: if `interior K_c = ∅`, every closed subset `H ⊆ K_c` has a
  connected complement in the plane. The components of the complement are open with frontier in `H`,
  so a bounded one would be a nonempty open subset of `K_c`; the unbounded ones all contain the
  connected exterior of a ball.
* **`carrier_isFull`**: the hull of every level of a `VirtualJuliaNest` is a compact connected full
  set when `interior K_c = ∅` (`carrier_isCompact_isConnected`).

Not proved: that the hull is full when `K_c` has interior (a continuum that goes around a Fatou
component is not), nor anything about the ψ-quadratic-like map on the hull.
-/

namespace MLC.Research.WV1

open Set Metric Topology MLC.Quadratic

noncomputable section

/-- **Polynomial convexity of the filled Julia set.** A bounded open set whose frontier lies in
`K_c` lies in `K_c`: the iterates `f_c^n` are bounded by the escape radius on the frontier, hence on
the set, by the maximum modulus principle. -/
theorem K_polynomially_convex (c : ℂ) {U : Set ℂ} (hU : Bornology.IsBounded U)
    (hfr : frontier U ⊆ K c) : U ⊆ K c := by
  intro z hz
  rw [mem_filled_julia_iff_orbit_le_escape_radius]
  intro n
  have hdiff : Differentiable ℂ (fun w : ℂ => orbit c w n) := by
    have h1 : Differentiable ℂ (fc c) := by
      unfold fc
      fun_prop
    exact h1.iterate n
  exact Complex.norm_le_of_forall_mem_frontier_norm_le hU hdiff.diffContOnCl
    (fun w hw => (mem_filled_julia_iff_orbit_le_escape_radius c w).1 (hfr hw) n)
    (subset_closure hz)

/-- The exterior of a closed ball of the plane is preconnected. -/
theorem isPreconnected_exterior {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {w : ℂ | R < ‖w‖} := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hprod : IsPreconnected (Ioi R ×ˢ sphere (0 : ℂ) 1) :=
    isPreconnected_Ioi.prod (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  have hcont : Continuous (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) := by fun_prop
  have himg := hprod.image _ hcont.continuousOn
  have heq : (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Ioi R ×ˢ sphere (0 : ℂ) 1) =
      {w : ℂ | R < ‖w‖} := by
    ext w
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hr' : R < r := hr
      have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
      show R < ‖(r : ℂ) * u‖
      rw [norm_mul, hu', mul_one, Complex.norm_real, Real.norm_of_nonneg (hR.trans hr'.le)]
      exact hr'
    · intro hw
      have hw' : R < ‖w‖ := hw
      have hn : 0 < ‖w‖ := lt_of_le_of_lt hR hw'
      have hn' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      refine ⟨(‖w‖, w / (‖w‖ : ℂ)), ⟨hw', ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hn.le,
          div_self hn.ne']
      · show (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) = w
        field_simp
  rw [← heq]
  exact himg

/-- **A closed subset of an interior-free filled Julia set has a connected complement.** If
`interior K_c = ∅` and `H ⊆ K_c` is closed, then `ℂ ∖ H` is connected: its components are open with
frontier in `H`, so a bounded one is a nonempty open subset of `K_c`
(`K_polynomially_convex`); the unbounded ones all contain the exterior of a ball. -/
theorem isConnected_compl_of_subset_K (c : ℂ) (hint : interior (K c) = ∅) {H : Set ℂ}
    (hHc : IsClosed H) (hH : H ⊆ K c) : IsConnected Hᶜ := by
  have hR0 : 0 ≤ R c := (R_pos c).le
  have hHopen : IsOpen Hᶜ := hHc.isOpen_compl
  have hE_sub : {w : ℂ | R c < ‖w‖} ⊆ Hᶜ := by
    intro w hw hwH
    have h1 := (mem_filled_julia_iff_orbit_le_escape_radius c w).1 (hH hwH) 0
    have h2 : R c < ‖w‖ := hw
    simp only [orbit_zero] at h1
    linarith
  have hE := isPreconnected_exterior hR0
  have hunb : ∀ z ∈ Hᶜ, ¬ Bornology.IsBounded (connectedComponentIn Hᶜ z) := by
    intro z hz hbd
    have hCopen : IsOpen (connectedComponentIn Hᶜ z) := hHopen.connectedComponentIn
    have hzC : z ∈ connectedComponentIn Hᶜ z := mem_connectedComponentIn hz
    have hfr : frontier (connectedComponentIn Hᶜ z) ⊆ H := by
      intro w hw
      by_contra hwH
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hHopen w hwH
      obtain ⟨y, hyC, hyd⟩ := Metric.mem_closure_iff.1 hw.1 r hr
      have hyb : y ∈ ball w r := by
        rw [mem_ball, dist_comm]
        exact hyd
      have hsub : ball w r ⊆ connectedComponentIn Hᶜ y :=
        (convex_ball w r).isPreconnected.subset_connectedComponentIn hyb hball
      have hCy : connectedComponentIn Hᶜ y = connectedComponentIn Hᶜ z :=
        (connectedComponentIn_eq hyC).symm
      rw [hCy] at hsub
      have hwC : w ∈ connectedComponentIn Hᶜ z := hsub (mem_ball_self hr)
      exact hw.2 (by rw [hCopen.interior_eq]; exact hwC)
    have hCK : connectedComponentIn Hᶜ z ⊆ K c := K_polynomially_convex c hbd (hfr.trans hH)
    have himp : connectedComponentIn Hᶜ z ⊆ interior (K c) := interior_maximal hCK hCopen
    rw [hint] at himp
    exact himp hzC
  have hext : ∀ z ∈ Hᶜ, {w : ℂ | R c < ‖w‖} ⊆ connectedComponentIn Hᶜ z := by
    intro z hz
    have hex : ∃ w ∈ connectedComponentIn Hᶜ z, R c < ‖w‖ := by
      by_contra hcon
      push_neg at hcon
      apply hunb z hz
      refine (isBounded_iff_subset_closedBall (0 : ℂ)).2 ⟨R c, fun w hw => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      exact hcon w hw
    obtain ⟨w, hwC, hwE⟩ := hex
    have hsub := hE.subset_connectedComponentIn (x := w) hwE hE_sub
    rw [(connectedComponentIn_eq hwC).symm] at hsub
    exact hsub
  have hx₀E : R c < ‖((R c + 1 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hx₀H : ((R c + 1 : ℝ) : ℂ) ∈ Hᶜ := hE_sub hx₀E
  have hall : Hᶜ ⊆ connectedComponentIn Hᶜ ((R c + 1 : ℝ) : ℂ) := by
    intro z hz
    have hx0C : ((R c + 1 : ℝ) : ℂ) ∈ connectedComponentIn Hᶜ z := hext z hz hx₀E
    rw [← connectedComponentIn_eq hx0C]
    exact mem_connectedComponentIn hz
  have hpre : IsPreconnected Hᶜ := by
    have : connectedComponentIn Hᶜ ((R c + 1 : ℝ) : ℂ) = Hᶜ :=
      Subset.antisymm (connectedComponentIn_subset _ _) hall
    rw [← this]
    exact isPreconnected_connectedComponentIn
  exact ⟨⟨_, hx₀H⟩, hpre⟩

/-- The hull of a level of a virtual Julia nest is compact and connected. -/
theorem carrier_isCompact_isConnected {c : ℂ} (V : VirtualJuliaNest c) (n : ℕ) :
    IsCompact (V.carrier n) ∧ IsConnected (V.carrier n) :=
  let h := Classical.choose_spec (exists_minimal_connected_hull
      (C := MLC.Quadratic.K c) (A := V.generatingSet n)
      (MLC.Quadratic.filled_julia_set_compact c)
      (MLC.Quadratic.filled_julia_set_connected_proved V.parameter_mem)
      (V.smallJulia_nonempty n |>.mono Set.subset_union_left)
      (Set.union_subset
        ((V.smallJulia_subset_julia n).trans (MLC.Quadratic.julia_subset_filled_julia c))
        ((V.critical_window_subset_julia n).trans (MLC.Quadratic.julia_subset_filled_julia c))))
  ⟨h.1, h.2.1⟩

/-- **The virtual hulls are compact connected full sets** when the filled Julia set has empty
interior: the complement of the hull of every level is connected. This is the hypothesis on the
filled set `K` of a pseudo-quadratic-like map (Kahn–Kapiamba–Lyubich, §2.1: `𝔎` and `𝔎'` are
compact connected full). -/
theorem carrier_isFull {c : ℂ} (V : VirtualJuliaNest c) (hint : interior (K c) = ∅) (n : ℕ) :
    IsConnected (V.carrier n)ᶜ :=
  isConnected_compl_of_subset_K c hint (carrier_isCompact_isConnected V n).1.isClosed
    (V.carrier_spec n).2

end

end MLC.Research.WV1

import Mlc.Foundations.FDynPhiMInjective

/-!
# The Mandelbrot set is connected

Douady–Hubbard. `Φ_M : ℂ ∖ M → {|w| > 1}` is a conformal isomorphism, so the equipotential
`{G_c(c) = t}` (`t > 0`) is the image of a circle under the continuous inverse and is connected.
The filled level set `K_t = {G_c(c) ≤ t}` is the equipotential together with the closures of the
bounded components of `{G_c(c) < t}`, each of which touches the equipotential; hence `K_t` is
connected. `M = ⋂ K_{1/(n+1)}` is a nested intersection of compact connected sets.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

/-- `Φ_M` maps open subsets of `ℂ ∖ M` to open sets. -/
theorem isOpenMap_phiMExt {s : Set ℂ} (hs : IsOpen s) (hsW : s ⊆ (MandelbrotSetᶜ : Set ℂ)) :
    IsOpen (PhiMExt '' s) := by
  have hWo : IsOpen (MandelbrotSetᶜ : Set ℂ) := isClosed_mandelbrot.isOpen_compl
  have hAn : AnalyticOnNhd ℂ PhiMExt (MandelbrotSetᶜ : Set ℂ) :=
    phiMExt_differentiableOn.analyticOnNhd hWo
  rcases hAn.is_constant_or_isOpen isConnected_compl_mandelbrot.isPreconnected with ⟨w, hw⟩ | h
  · exact absurd ⟨w, hw⟩ phiMExt_not_const
  · exact h s hsW hs

/-- The inverse of `Φ_M`, as a function on `ℂ`. -/
def psiM : ℂ → ℂ := Function.invFunOn PhiMExt (MandelbrotSetᶜ : Set ℂ)

lemma psiM_mem {w : ℂ} (hw : 1 < ‖w‖) : psiM w ∈ (MandelbrotSetᶜ : Set ℂ) ∧ PhiMExt (psiM w) = w := by
  obtain ⟨c, hc, rfl⟩ := phiMExt_surjective hw
  exact ⟨Function.invFunOn_mem (f := PhiMExt) (s := (MandelbrotSetᶜ : Set ℂ)) ⟨c, hc, rfl⟩,
    Function.invFunOn_eq (f := PhiMExt) (s := (MandelbrotSetᶜ : Set ℂ)) ⟨c, hc, rfl⟩⟩

lemma psiM_phiMExt {c : ℂ} (hc : c ∈ (MandelbrotSetᶜ : Set ℂ)) : psiM (PhiMExt c) = c :=
  phiMExt_injOn (psiM_mem (one_lt_norm_phiMExt hc)).1 hc (psiM_mem (one_lt_norm_phiMExt hc)).2

lemma continuousOn_psiM : ContinuousOn psiM {w : ℂ | 1 < ‖w‖} := by
  rw [continuousOn_open_iff (isOpen_lt continuous_const continuous_norm)]
  intro t ht
  have hWo : IsOpen (MandelbrotSetᶜ : Set ℂ) := isClosed_mandelbrot.isOpen_compl
  have hopen : IsOpen (PhiMExt '' (t ∩ (MandelbrotSetᶜ : Set ℂ))) :=
    isOpenMap_phiMExt (ht.inter hWo) inter_subset_right
  convert hopen using 1
  ext w
  constructor
  · rintro ⟨hw, hwt⟩
    exact ⟨psiM w, ⟨hwt, (psiM_mem hw).1⟩, (psiM_mem hw).2⟩
  · rintro ⟨c, ⟨hct, hcW⟩, rfl⟩
    refine ⟨one_lt_norm_phiMExt hcW, ?_⟩
    show psiM (PhiMExt c) ∈ t
    rw [psiM_phiMExt hcW]; exact hct

lemma greenM_nonneg (c : ℂ) : 0 ≤ greenM c := by
  rw [greenM_eq_two_mul]; have := green_function_nonneg c 0; linarith

lemma isCompact_sublevel_greenM (t : ℝ) : IsCompact {c : ℂ | greenM c ≤ t} := by
  convert isCompact_greenM_band 0 t using 1
  ext c; simp [greenM_nonneg c]

/-- The equipotential `{G_c(c) = t}` is connected for `t > 0` (the homeomorphic image of a circle). -/
theorem isConnected_equipotential {t : ℝ} (ht : 0 < t) : IsConnected {c : ℂ | greenM c = t} := by
  have hr : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have hS : IsConnected (sphere (0 : ℂ) (Real.exp t)) :=
    isConnected_sphere (by simp) _ (Real.exp_pos t).le
  have hEq : {c : ℂ | greenM c = t} = psiM '' sphere (0 : ℂ) (Real.exp t) := by
    ext c
    constructor
    · intro hc
      have hcW : c ∈ (MandelbrotSetᶜ : Set ℂ) := fun hM => by
        have := greenM_eq_zero_iff.mpr hM
        simp only [Set.mem_ofPred_eq] at hc; linarith
      refine ⟨PhiMExt c, ?_, psiM_phiMExt hcW⟩
      rw [mem_sphere, dist_zero_right, norm_phiMExt hcW]
      simp only [Set.mem_ofPred_eq] at hc; rw [hc]
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere, dist_zero_right] at hw
      have hw1 : 1 < ‖w‖ := by rw [hw]; exact hr
      obtain ⟨hW, hΦ⟩ := psiM_mem hw1
      have := norm_phiMExt hW
      rw [hΦ, hw] at this
      exact Real.exp_injective this.symm
  rw [hEq]
  exact hS.image _ (continuousOn_psiM.mono fun w hw => by
    rw [mem_sphere, dist_zero_right] at hw; show 1 < ‖w‖; rw [hw]; exact hr)

/-- The filled level sets `K_t = {G_c(c) ≤ t}` are connected for `t > 0`. -/
theorem isPreconnected_sublevel_greenM {t : ℝ} (ht : 0 < t) :
    IsPreconnected {c : ℂ | greenM c ≤ t} := by
  set K : Set ℂ := {c | greenM c ≤ t} with hK
  set D : Set ℂ := {c | greenM c < t} with hD
  set Γ : Set ℂ := {c | greenM c = t} with hΓ
  have hKc : IsClosed K := isClosed_le continuous_greenM continuous_const
  have hDo : IsOpen D := isOpen_lt continuous_greenM continuous_const
  have hΓc := isConnected_equipotential ht
  obtain ⟨x, hx⟩ := hΓc.nonempty
  have hΓK : Γ ⊆ K := fun c hc => le_of_eq hc
  refine isPreconnected_of_forall x fun y hy => ?_
  by_cases hyΓ : y ∈ Γ
  · exact ⟨Γ, hΓK, hx, hyΓ, hΓc.isPreconnected⟩
  have hyD : y ∈ D := lt_of_le_of_ne hy hyΓ
  set U := connectedComponentIn D y with hU
  have hUD : U ⊆ D := connectedComponentIn_subset D y
  have hUo : IsOpen U := hDo.connectedComponentIn
  have hyU : y ∈ U := mem_connectedComponentIn hyD
  have hUb : Bornology.IsBounded U :=
    (isCompact_sublevel_greenM t).isBounded.subset (fun c hc => (le_of_lt (hUD hc) : greenM c ≤ t))
  -- a point of `closure U` outside `U`
  have hfr : ∃ p ∈ closure U, p ∉ U := by
    by_contra hno
    push Not at hno
    have hcl : IsClosed U := closure_subset_iff_isClosed.1 hno
    have := IsClopen.eq_univ ⟨hcl, hUo⟩ ⟨y, hyU⟩
    exact NormedSpace.unbounded_univ ℝ ℂ (this ▸ hUb)
  obtain ⟨p, hpcl, hpU⟩ := hfr
  have hpK : p ∈ K := (closure_minimal (fun c hc => (le_of_lt (hUD hc) : greenM c ≤ t)) hKc) hpcl
  have hpΓ : p ∈ Γ := by
    by_contra hpΓ
    have hpD : p ∈ D := lt_of_le_of_ne hpK hpΓ
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hpcl _ hDo.connectedComponentIn
      (mem_connectedComponentIn hpD)
    have e1 : connectedComponentIn D p = connectedComponentIn D q := connectedComponentIn_eq hq1
    have e2 : U = connectedComponentIn D q := connectedComponentIn_eq (hU ▸ hq2)
    exact hpU (by rw [e2, ← e1]; exact mem_connectedComponentIn hpD)
  refine ⟨Γ ∪ closure U, ?_, Or.inl hx, Or.inr (subset_closure hyU), ?_⟩
  · exact union_subset hΓK ((closure_minimal (fun c hc => (le_of_lt (hUD hc) : greenM c ≤ t)) hKc))
  · exact hΓc.isPreconnected.union p hpΓ hpcl
      (isPreconnected_connectedComponentIn.closure)

lemma mandelbrot_eq_sublevel : MandelbrotSet = {c : ℂ | greenM c ≤ 0} := by
  ext c
  rw [← greenM_eq_zero_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h; exact h.le
  · intro h; exact le_antisymm h (greenM_nonneg c)

/-- **The Mandelbrot set is connected.** -/
theorem isPreconnected_mandelbrot : IsPreconnected MandelbrotSet := by
  intro u v hu hv hMuv ⟨a, haM, hau⟩ ⟨b, hbM, hbv⟩
  by_contra hno
  rw [Set.not_nonempty_iff_eq_empty] at hno
  have hMc := isCompact_mandelbrot
  set A : Set ℂ := MandelbrotSet \ v with hA
  set B : Set ℂ := MandelbrotSet \ u with hB
  have hAc : IsCompact A := hMc.diff hv
  have hBc : IsCompact B := hMc.diff hu
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x ⟨hxM, hxv⟩ ⟨_, hxu⟩
    rcases hMuv hxM with h | h
    · exact hxu h
    · exact hxv h
  have haA : a ∈ A := ⟨haM, fun hav => by
    have : a ∈ MandelbrotSet ∩ (u ∩ v) := ⟨haM, hau, hav⟩
    rw [hno] at this; exact this⟩
  have hbB : b ∈ B := ⟨hbM, fun hbu => by
    have : b ∈ MandelbrotSet ∩ (u ∩ v) := ⟨hbM, hbu, hbv⟩
    rw [hno] at this; exact this⟩
  obtain ⟨P, Q, hP, hQ, hAP, hBQ, hPQ⟩ := SeparatedNhds.of_isCompact_isCompact hAc hBc hAB
  have hMPQ : MandelbrotSet ⊆ P ∪ Q := fun x hx => by
    rcases hMuv hx with h | h
    · by_cases hxv : x ∈ v
      · right; exact hBQ ⟨hx, fun hxu => by
          have : x ∈ MandelbrotSet ∩ (u ∩ v) := ⟨hx, hxu, hxv⟩
          rw [hno] at this; exact this⟩
      · left; exact hAP ⟨hx, hxv⟩
    · by_cases hxu : x ∈ u
      · left; exact hAP ⟨hx, fun hxv => by
          have : x ∈ MandelbrotSet ∩ (u ∩ v) := ⟨hx, hxu, hxv⟩
          rw [hno] at this; exact this⟩
      · right; exact hBQ ⟨hx, hxu⟩
  -- `K_{1/(n+1)}` eventually lies in `P ∪ Q`
  set F : ℕ → Set ℂ := fun n => {c : ℂ | greenM c ≤ 1 / ((n : ℝ) + 1)} \ (P ∪ Q) with hF
  have hFc : ∀ n, IsClosed (F n) := fun n =>
    (isClosed_le continuous_greenM continuous_const).sdiff (hP.union hQ)
  have hFdir : Directed (· ⊇ ·) F := by
    intro m n
    refine ⟨max m n, fun c hc => ?_, fun c hc => ?_⟩
    · refine ⟨(show greenM c ≤ _ from le_trans (show greenM c ≤ 1 / (((max m n : ℕ) : ℝ) + 1) from hc.1) ?_), hc.2⟩
      apply one_div_le_one_div_of_le (by positivity)
      have : (m : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_left m n
      linarith
    · refine ⟨(show greenM c ≤ _ from le_trans (show greenM c ≤ 1 / (((max m n : ℕ) : ℝ) + 1) from hc.1) ?_), hc.2⟩
      apply one_div_le_one_div_of_le (by positivity)
      have : (n : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_right m n
      linarith
  have hK1 : IsCompact {c : ℂ | greenM c ≤ 1 / (((0 : ℕ) : ℝ) + 1)} := isCompact_sublevel_greenM _
  have hinter : {c : ℂ | greenM c ≤ 1 / (((0 : ℕ) : ℝ) + 1)} ∩ ⋂ n, F n = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro c ⟨-, hc⟩
    rw [Set.mem_iInter] at hc
    have hg : greenM c ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have : greenM c ≤ 1 / ((n : ℝ) + 1) := (hc n).1
      linarith
    have hcM : c ∈ MandelbrotSet := by rw [mandelbrot_eq_sublevel]; exact hg
    exact (hc 0).2 (hMPQ hcM)
  obtain ⟨n, hn⟩ := hK1.elim_directed_family_closed F hFc (Set.disjoint_iff_inter_eq_empty.2 hinter) hFdir
  have hnpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hKn : {c : ℂ | greenM c ≤ 1 / ((n : ℝ) + 1)} ⊆ P ∪ Q := by
    intro c hc
    by_contra hcPQ
    have hc1 : greenM c ≤ 1 / (((0 : ℕ) : ℝ) + 1) := by
      refine le_trans hc ?_
      apply one_div_le_one_div_of_le (by norm_num)
      simp
    have : c ∈ {c : ℂ | greenM c ≤ 1 / (((0 : ℕ) : ℝ) + 1)} ∩ F n := ⟨hc1, hc, hcPQ⟩
    exact Set.disjoint_iff.1 hn this
  have hcon := isPreconnected_sublevel_greenM hnpos
  have haK : a ∈ {c : ℂ | greenM c ≤ 1 / ((n : ℝ) + 1)} := by
    have : greenM a = 0 := greenM_eq_zero_iff.mpr haM
    simp only [Set.mem_ofPred_eq, this]; exact hnpos.le
  have hbK : b ∈ {c : ℂ | greenM c ≤ 1 / ((n : ℝ) + 1)} := by
    have : greenM b = 0 := greenM_eq_zero_iff.mpr hbM
    simp only [Set.mem_ofPred_eq, this]; exact hnpos.le
  obtain ⟨x, -, hxP, hxQ⟩ := hcon P Q hP hQ hKn ⟨a, haK, hAP haA⟩ ⟨b, hbK, hBQ hbB⟩
  exact Set.disjoint_left.1 hPQ hxP hxQ

/-- **Douady–Hubbard: the Mandelbrot set is connected.** -/
theorem isConnected_mandelbrot_set : IsConnected MandelbrotSet :=
  ⟨⟨0, show (0 : ℂ) ∈ MandelbrotSet from ⟨0, fun n => by
    have : orbit 0 0 n = 0 := by
      induction n with
      | zero => simp [orbit]
      | succ n ih => simp [orbit_succ, fc, ih]
    simp [this]⟩⟩, isPreconnected_mandelbrot⟩

end

end MLC.Quadratic

import Mlc.Foundations.FDynMandelbrotConnected

/-!
# Parameter rays

The parameter ray of external angle `θ` is `R_θ(r) = Φ_M⁻¹(r · e^{2πiθ})`, `r > 1`.
It is a continuous injective curve in `ℂ ∖ M` along which `G_c(c) = log r`; different
`(θ mod 1, r)` give different points. Its accumulation set `⋂ₙ closure R_θ((1, 1 + 1/(n+1)))` as
`r ↓ 1` is a non-empty compact connected subset of `M`. (Landing, i.e. that this set is a single
point, is the next question.)
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

/-- A nested sequence of compact connected subsets of the plane has connected intersection. -/
theorem isPreconnected_iInter_antitone {S : ℕ → Set ℂ} (hanti : Antitone S)
    (hc : ∀ n, IsCompact (S n)) (hconn : ∀ n, IsPreconnected (S n)) :
    IsPreconnected (⋂ n, S n) := by
  intro u v hu hv hSuv ⟨a, haS, hau⟩ ⟨b, hbS, hbv⟩
  by_contra hno
  rw [Set.not_nonempty_iff_eq_empty] at hno
  set T : Set ℂ := ⋂ n, S n with hT
  have hTc : IsCompact T := by
    refine (hc 0).of_isClosed_subset (isClosed_iInter fun n => (hc n).isClosed) ?_
    exact iInter_subset _ 0
  set A : Set ℂ := T \ v with hA
  set B : Set ℂ := T \ u with hB
  have hAc : IsCompact A := hTc.diff hv
  have hBc : IsCompact B := hTc.diff hu
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x ⟨hxM, hxv⟩ ⟨_, hxu⟩
    rcases hSuv hxM with h | h
    · exact hxu h
    · exact hxv h
  have hboth : ∀ x ∈ T, x ∈ u → x ∉ v := fun x hx hxu hxv => by
    have : x ∈ T ∩ (u ∩ v) := ⟨hx, hxu, hxv⟩
    rw [hno] at this; exact this
  have haA : a ∈ A := ⟨haS, hboth a haS hau⟩
  have hbB : b ∈ B := ⟨hbS, fun hbu => hboth b hbS hbu hbv⟩
  obtain ⟨P, Q, hP, hQ, hAP, hBQ, hPQ⟩ := SeparatedNhds.of_isCompact_isCompact hAc hBc hAB
  have hTPQ : T ⊆ P ∪ Q := fun x hx => by
    rcases hSuv hx with h | h
    · by_cases hxv : x ∈ v
      · right; exact hBQ ⟨hx, fun hxu => hboth x hx hxu hxv⟩
      · left; exact hAP ⟨hx, hxv⟩
    · by_cases hxu : x ∈ u
      · left; exact hAP ⟨hx, hboth x hx hxu⟩
      · right; exact hBQ ⟨hx, hxu⟩
  have hF : ∀ n, IsClosed (S n \ (P ∪ Q)) := fun n => (hc n).isClosed.sdiff (hP.union hQ)
  have hdir : Directed (· ⊇ ·) (fun n => S n \ (P ∪ Q)) := by
    intro m n
    exact ⟨max m n, sdiff_subset_sdiff_left (hanti (le_max_left _ _)),
      sdiff_subset_sdiff_left (hanti (le_max_right _ _))⟩
  have hint : S 0 ∩ ⋂ n, (S n \ (P ∪ Q)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨-, hx⟩
    rw [Set.mem_iInter] at hx
    have hxT : x ∈ T := Set.mem_iInter.2 fun n => (hx n).1
    exact (hx 0).2 (hTPQ hxT)
  obtain ⟨n, hn⟩ := (hc 0).elim_directed_family_closed _ hF (Set.disjoint_iff_inter_eq_empty.2 hint) hdir
  have hSn : S n ⊆ P ∪ Q := by
    intro x hx
    by_contra hxPQ
    have : x ∈ S 0 ∩ (S n \ (P ∪ Q)) := ⟨hanti (Nat.zero_le n) hx, hx, hxPQ⟩
    exact Set.disjoint_iff.1 hn this
  obtain ⟨x, -, hxP, hxQ⟩ := hconn n P Q hP hQ hSn
    ⟨a, Set.mem_iInter.1 haS n, hAP haA⟩ ⟨b, Set.mem_iInter.1 hbS n, hBQ hbB⟩
  exact Set.disjoint_left.1 hPQ hxP hxQ

/-- The point `r · e^{2πiθ}`. -/
def paraRayPt (θ r : ℝ) : ℂ := (r : ℂ) * Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I)

lemma norm_paraRayPt (θ : ℝ) {r : ℝ} (hr : 0 ≤ r) : ‖paraRayPt θ r‖ = r := by
  unfold paraRayPt
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, mul_one]

lemma continuous_paraRayPt (θ : ℝ) : Continuous (paraRayPt θ) := by
  unfold paraRayPt; fun_prop

/-- The parameter ray of angle `θ`. -/
def paraRay (θ r : ℝ) : ℂ := psiM (paraRayPt θ r)

lemma one_lt_norm_paraRayPt {θ r : ℝ} (hr : 1 < r) : 1 < ‖paraRayPt θ r‖ := by
  rw [norm_paraRayPt θ (by linarith)]; exact hr

lemma paraRay_mem {θ r : ℝ} (hr : 1 < r) : paraRay θ r ∈ (MandelbrotSetᶜ : Set ℂ) :=
  (psiM_mem (one_lt_norm_paraRayPt hr)).1

/-- `Φ_M` of the ray point is the point `r e^{2πiθ}`. -/
theorem phiMExt_paraRay {θ r : ℝ} (hr : 1 < r) : PhiMExt (paraRay θ r) = paraRayPt θ r :=
  (psiM_mem (one_lt_norm_paraRayPt hr)).2

/-- Along the parameter ray, `G_c(c) = log r`. -/
theorem greenM_paraRay {θ r : ℝ} (hr : 1 < r) : greenM (paraRay θ r) = Real.log r := by
  have h := norm_phiMExt (paraRay_mem (θ := θ) hr)
  rw [phiMExt_paraRay hr, norm_paraRayPt θ (by linarith)] at h
  have h' : Real.log r = greenM (paraRay θ r) := by
    conv_lhs => rw [h]
    rw [Real.log_exp]
  exact h'.symm

/-- The parameter ray is continuous. -/
theorem continuousOn_paraRay (θ : ℝ) : ContinuousOn (paraRay θ) (Set.Ioi 1) := by
  refine continuousOn_psiM.comp (continuous_paraRayPt θ).continuousOn fun r hr => ?_
  exact one_lt_norm_paraRayPt hr

/-- Distinct points `(r, θ mod 1)` give distinct points of the parameter plane: two parameter
rays points coincide iff the points `r e^{2πiθ}` do. -/
theorem paraRay_eq_iff {θ θ' r r' : ℝ} (hr : 1 < r) (hr' : 1 < r') :
    paraRay θ r = paraRay θ' r' ↔ paraRayPt θ r = paraRayPt θ' r' := by
  constructor
  · intro h
    rw [← phiMExt_paraRay hr, ← phiMExt_paraRay hr', h]
  · intro h
    unfold paraRay; rw [h]

/-- The tail of the ray inside the equipotential `G ≤ log (1 + 1/(n+1))`. -/
def rayTail (θ : ℝ) (n : ℕ) : Set ℂ := closure (paraRay θ '' Set.Ioo 1 (1 + 1 / ((n : ℝ) + 1)))

/-- The accumulation set of the parameter ray at `r ↓ 1`. -/
def rayAccum (θ : ℝ) : Set ℂ := ⋂ n, rayTail θ n

lemma rayTail_subset (θ : ℝ) (n : ℕ) :
    rayTail θ n ⊆ {c : ℂ | greenM c ≤ Real.log (1 + 1 / ((n : ℝ) + 1))} := by
  refine closure_minimal ?_ (isClosed_le continuous_greenM continuous_const)
  rintro _ ⟨r, ⟨hr1, hr2⟩, rfl⟩
  show greenM (paraRay θ r) ≤ _
  rw [greenM_paraRay hr1]
  exact Real.log_le_log (by linarith) hr2.le

lemma isCompact_rayTail (θ : ℝ) (n : ℕ) : IsCompact (rayTail θ n) :=
  (isCompact_sublevel_greenM _).of_isClosed_subset isClosed_closure (rayTail_subset θ n)

lemma isPreconnected_rayTail (θ : ℝ) (n : ℕ) : IsPreconnected (rayTail θ n) := by
  refine IsPreconnected.closure ?_
  refine isPreconnected_Ioo.image _ ((continuousOn_paraRay θ).mono ?_)
  intro r hr; exact hr.1

lemma antitone_rayTail (θ : ℝ) : Antitone (rayTail θ) := by
  intro m n hmn
  refine closure_mono (image_mono (Set.Ioo_subset_Ioo le_rfl ?_))
  have : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have := one_div_le_one_div_of_le (by positivity : 0 < (m : ℝ) + 1) (by linarith : (m : ℝ) + 1 ≤ n + 1)
  linarith

lemma rayTail_nonempty (θ : ℝ) (n : ℕ) : (rayTail θ n).Nonempty := by
  refine ⟨paraRay θ (1 + 1 / (2 * ((n : ℝ) + 1))), subset_closure ⟨_, ⟨?_, ?_⟩, rfl⟩⟩
  · have : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    linarith
  · have h1 : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity); nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith

/-- **The accumulation set of a parameter ray lies in `M`.** -/
theorem rayAccum_subset_mandelbrot (θ : ℝ) : rayAccum θ ⊆ MandelbrotSet := by
  intro c hc
  rw [mandelbrot_eq_sublevel]
  show greenM c ≤ 0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have h1 := rayTail_subset θ n (Set.mem_iInter.1 hc n)
  have h2 : Real.log (1 + 1 / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1))
    linarith
  simp only [Set.mem_ofPred_eq] at h1
  linarith

/-- **The accumulation set of a parameter ray is compact.** -/
theorem isCompact_rayAccum (θ : ℝ) : IsCompact (rayAccum θ) :=
  (isCompact_rayTail θ 0).of_isClosed_subset
    (isClosed_iInter fun n => (isCompact_rayTail θ n).isClosed) (iInter_subset _ 0)

/-- **The accumulation set of a parameter ray is non-empty and connected.** -/
theorem isConnected_rayAccum (θ : ℝ) : IsConnected (rayAccum θ) := by
  refine ⟨?_, isPreconnected_iInter_antitone (antitone_rayTail θ) (isCompact_rayTail θ)
    (isPreconnected_rayTail θ)⟩
  exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (rayTail θ)
    (fun n => antitone_rayTail θ (Nat.le_succ n)) (rayTail_nonempty θ) (isCompact_rayTail θ 0)
    (fun n => (isCompact_rayTail θ n).isClosed))

end

end MLC.Quadratic

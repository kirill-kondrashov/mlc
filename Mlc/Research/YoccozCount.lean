import Mlc.Research.YoccozJoint

/-!
# The parameter pieces and the count outside `K`

Over the wake of an `AlphaPair`, or for any `GraphFamily` over `W`, let `Q_n` be the set of the `c` with the critical value `c` in the domain of depth `n` of `f_c`. The *parameter piece*
`𝒫_n` is the component of `Q_n` that contains `c₀`.

* `GraphFamily.isOpen_famParaPiece`, `GraphFamily.mem_famParaPiece_of_closure`: `𝒫_n` is open, and closed in `Q_n`.
* **`GraphFamily.ray_mem_famPiece`**: if the point of `𝒫_n` with the exterior coordinate `ζ` is off `M`, the point of `f_{c₀}` with the coordinate `ζ` is
  in the piece `P_n(c₀)` of the critical value.
* **`GraphFamily.encard_famParaPiece_le`** (the count): `Φ_M(c)^(2^k) = w` has in `𝒫_n ∖ M` at most as many solutions as `f_{c₀}^k(y) = v` has in
  `P_n(c₀)`.
* `encard_iterate_fibre_le`: this number is at most `2^v`, where `v` is the number of the pieces on the orbit that contain the critical point
  (`critCount`).
* `AlphaPair.encard_paraPiece_le_critCount`: the count for the star at `α`.

This is Lemma 3 of `docs/plans/yoccoz_theorem_proof.md`, step Y3 of `docs/plans/yoccoz_theorem.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c c₀ y : ℂ} {a b ρ : ℝ} {p : ℕ}

/-- **The parameter domain `Q_n`** in the open set `W`. -/
def paraDom (a : ℝ) (p : ℕ) (ρ : ℝ) (W : Set ℂ) (n : ℕ) : Set ℂ := {c | c ∈ W ∧ (c, c) ∈ jointDom a p ρ n}

/-- **The parameter piece `𝒫_n`** of `c₀`. -/
def paraPiece (a : ℝ) (p : ℕ) (ρ : ℝ) (W : Set ℂ) (n : ℕ) (c₀ : ℂ) : Set ℂ := connectedComponentIn (paraDom a p ρ W n) c₀

/-- The parameter domain `Q_n` of a family of graphs. -/
def famParaDom (Γ : ℂ → Set ℂ) (ρ : ℝ) (W : Set ℂ) (n : ℕ) : Set ℂ := {c | c ∈ W ∧ (c, c) ∈ famDom Γ ρ n}

/-- The parameter piece `𝒫_n` of `c₀` for a family of graphs. -/
def famParaPiece (Γ : ℂ → Set ℂ) (ρ : ℝ) (W : Set ℂ) (n : ℕ) (c₀ : ℂ) : Set ℂ := connectedComponentIn (famParaDom Γ ρ W n) c₀

/-- `W` contains whole parameter rays. -/
def RayClosed (W : Set ℂ) : Prop := ∀ ξ r r' : ℝ, 1 < r → 1 < r' → paraRay ξ r ∈ W → paraRay ξ r' ∈ W

/-! ## The push along the parameter rays -/

/-- The push along the parameter rays: the potentials above `log r` go to `log r`. -/
def paraPush (r : ℝ) (x : ℂ) : ℂ := open scoped Classical in
  if x ∈ MandelbrotSet then x else psiM (((r / max r ‖PhiMExt x‖ : ℝ) : ℂ) * PhiMExt x)

lemma paraPush_paraRay {r η t : ℝ} (hr : 1 < r) (ht : 1 < t) : paraPush r (paraRay η t) = paraRay η (min t r) := by
  unfold paraPush
  rw [ite_eq_right (paraRay_mem ht), phiMExt_paraRay ht, norm_paraRayPt η (by linarith)]
  unfold paraRay paraRayPt
  congr 1
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rcases le_total t r with h | h
  · rw [max_eq_left h, min_eq_left h, div_self (by linarith), one_mul]
  · rw [max_eq_right h, min_eq_right h, div_mul_cancel₀ _ (by linarith)]

lemma exists_eq_paraRay {x : ℂ} (hx : x ∉ MandelbrotSet) : ∃ η t, 1 < t ∧ x = paraRay η t := by
  have hΦ := one_lt_norm_phiMExt hx
  refine ⟨Complex.arg (PhiMExt x) / (2 * π), ‖PhiMExt x‖, hΦ, ?_⟩
  have : PhiMExt x = paraRayPt (Complex.arg (PhiMExt x) / (2 * π)) ‖PhiMExt x‖ := by
    unfold paraRayPt
    have h2 : (((2 * π * (Complex.arg (PhiMExt x) / (2 * π)) : ℝ)) : ℂ) = (Complex.arg (PhiMExt x) : ℂ) := by push_cast; field_simp
    rw [h2]; exact (Complex.norm_mul_exp_arg_mul_I _).symm
  unfold paraRay
  rw [← this, psiM_phiMExt hx]

lemma paraPush_of_greenM_le {r : ℝ} (hr : 1 < r) {x : ℂ} (hx : greenM x ≤ Real.log r) : paraPush r x = x := by
  by_cases hM : x ∈ MandelbrotSet
  · unfold paraPush; rw [ite_eq_left hM]
  · obtain ⟨η, t, ht, rfl⟩ := exists_eq_paraRay hM
    rw [greenM_paraRay ht] at hx
    rw [paraPush_paraRay hr ht, min_eq_left ((Real.log_le_log_iff (by linarith) (by linarith)).1 hx)]

lemma greenM_paraPush_le {r : ℝ} (hr : 1 < r) (x : ℂ) : greenM (paraPush r x) ≤ Real.log r := by
  by_cases hM : x ∈ MandelbrotSet
  · rw [paraPush_of_greenM_le hr (by rw [greenM_eq_zero_iff.2 hM]; exact (Real.log_pos hr).le), greenM_eq_zero_iff.2 hM]
    exact (Real.log_pos hr).le
  · obtain ⟨η, t, ht, rfl⟩ := exists_eq_paraRay hM
    rw [paraPush_paraRay hr ht, greenM_paraRay (lt_min ht hr)]
    exact Real.log_le_log (by linarith [lt_min ht hr]) (min_le_right _ _)

lemma continuous_paraPush {r : ℝ} (hr : 1 < r) : Continuous (paraPush r) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hM : x ∈ MandelbrotSet
  · have h1 : ∀ᶠ z in 𝓝 x, greenM z < Real.log r :=
      (continuous_greenM.tendsto x).eventually (gt_mem_nhds (by rw [greenM_eq_zero_iff.2 hM]; exact Real.log_pos hr))
    refine continuousAt_id.congr ?_
    filter_upwards [h1] with z hz using (paraPush_of_greenM_le hr hz.le).symm
  · have e : (fun z => psiM (((r / max r ‖PhiMExt z‖ : ℝ) : ℂ) * PhiMExt z)) =ᶠ[𝓝 x] paraPush r := by
      filter_upwards [isClosed_mandelbrot.isOpen_compl.mem_nhds hM] with z hz
      unfold paraPush; rw [ite_eq_right hz]
    refine ContinuousAt.congr ?_ e
    have c1 := continuousAt_phiMExt hM
    have hm : 0 < max r ‖PhiMExt x‖ := (zero_lt_one.trans hr).trans_le (le_max_left _ _)
    have c2 : ContinuousAt (fun z => ((r / max r ‖PhiMExt z‖ : ℝ) : ℂ) * PhiMExt z) x :=
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div (continuousAt_const.max c1.norm) hm.ne')).mul c1
    refine ContinuousAt.comp (g := psiM) ?_ c2
    refine continuousOn_psiM.continuousAt ((isOpen_lt continuous_const continuous_norm).mem_nhds ?_)
    show 1 < ‖((r / max r ‖PhiMExt x‖ : ℝ) : ℂ) * PhiMExt x‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, lt_div_iff₀ hm, one_mul]
    have h1 := one_lt_norm_phiMExt hM
    refine max_lt ?_ ?_ <;> nlinarith

lemma eG_lt_of_ray {ξ r : ℝ} (hr : 1 < r) : eG (paraRay ξ r) < r := (exterior_levels hr rfl).2.2.1

namespace GraphFamily

variable {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop}

/-- The points of `𝒯_n` on a dynamical ray. -/
lemma dynRay_mem_famDom_iff (F : GraphFamily W Γ Θ) (hc : c ∈ W) {n : ℕ} {φ s : ℝ} (hs : eG c < s) :
    (c, dynRay c φ s) ∈ famDom Γ ρ n ↔ 2 ^ n * Real.log s < ρ ∧ ¬ Θ (2 ^ n * φ) := by
  have h1 : eG c < s ^ 2 ^ n := hs.trans_le (le_self_pow₀ ((one_le_eG c).trans hs.le) (by positivity))
  unfold famDom
  simp only [mem_ofPred_eq]
  rw [iterate_dynRay c n _ _ hs, green_dynRay h1, F.ray c hc _ _ h1, Real.log_pow]
  push_cast
  rfl

/-- The parameters of the exterior of `M` in `Q_n`. -/
lemma paraRay_mem_famParaDom_iff (F : GraphFamily W Γ Θ) {n : ℕ} {ξ r : ℝ} (hr : 1 < r) (hW : paraRay ξ r ∈ W) :
    paraRay ξ r ∈ famParaDom Γ ρ W n ↔ 2 ^ n * Real.log r < ρ ∧ ¬ Θ (2 ^ n * ξ) := by
  have := F.dynRay_mem_famDom_iff (ρ := ρ) (n := n) hW (φ := ξ) (eG_lt_of_ray (ξ := ξ) hr)
  rw [dynRay_paraRay hr] at this
  exact ⟨fun h => this.1 h.2, fun h => ⟨hW, this.2 h⟩⟩

lemma isOpen_famParaDom (F : GraphFamily W Γ Θ) (n : ℕ) : IsOpen (famParaDom Γ ρ W n) := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨hcW, hc⟩
  have h1 := ((continuous_id.prodMk continuous_id).tendsto c).eventually (F.mem_famDom_eventually hcW hc)
  filter_upwards [F.isOpen.mem_nhds hcW, h1] with d d1 d2 using ⟨d1, d2⟩

lemma isOpen_famParaPiece (F : GraphFamily W Γ Θ) (n : ℕ) : IsOpen (famParaPiece Γ ρ W n c₀) :=
  (F.isOpen_famParaDom n).connectedComponentIn

/-- `𝒫_n` is closed in `Q_n`. -/
lemma mem_famParaPiece_of_closure (F : GraphFamily W Γ Θ) {n : ℕ} (hx : c ∈ closure (famParaPiece Γ ρ W n c₀))
    (hc : c ∈ famParaDom Γ ρ W n) : c ∈ famParaPiece Γ ρ W n c₀ := by
  by_contra h
  refine frontier_component_disjoint (F.isOpen_famParaDom (ρ := ρ) n) (x := c) (y := c₀) ?_ hc
  rw [(F.isOpen_famParaDom (ρ := ρ) n).connectedComponentIn.frontier_eq]
  exact ⟨hx, h⟩

/-- The push stays in `Q_n`. -/
lemma paraPush_mem (F : GraphFamily W Γ Θ) (hW : RayClosed W) {n : ℕ} {r : ℝ} (hr : 1 < r) (hc : c ∈ famParaDom Γ ρ W n) :
    paraPush r c ∈ famParaDom Γ ρ W n := by
  by_cases hM : c ∈ MandelbrotSet
  · unfold paraPush; rwa [ite_eq_left hM]
  · obtain ⟨ξ, t, ht, rfl⟩ := exists_eq_paraRay hM
    have hW' := hW ξ t _ ht (lt_min ht hr) hc.1
    rw [paraPush_paraRay hr ht]
    rw [F.paraRay_mem_famParaDom_iff ht hc.1] at hc
    rw [F.paraRay_mem_famParaDom_iff (lt_min ht hr) hW']
    refine ⟨lt_of_le_of_lt ?_ hc.1, hc.2⟩
    have := Real.log_le_log (by linarith [lt_min ht hr]) (min_le_left t r)
    gcongr

/-- **The angles of the parameter piece are angles of the piece of the critical value.** -/
theorem ray_mem_famPiece (F : GraphFamily W Γ Θ) (hW : RayClosed W) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) {n : ℕ} {ξ r : ℝ}
    (hr : 1 < r) (hx : paraRay ξ r ∈ famParaPiece Γ ρ W n c₀) :
    dynRay c₀ ξ r ∈ famPiece Γ ρ n c₀ c₀ := by
  set Q := famParaDom Γ ρ W n with hQ
  have hxQ : paraRay ξ r ∈ Q := connectedComponentIn_subset _ _ hx
  have hc₀Q : c₀ ∈ Q := connectedComponentIn_nonempty_iff.1 ⟨_, hx⟩
  have hang := (F.paraRay_mem_famParaDom_iff hr hxQ.1).1 hxQ
  -- a path from the parameter to `c₀`, pushed below the potential `log r`
  have hpc : IsPathConnected (connectedComponentIn Q c₀) :=
    (F.isOpen_famParaPiece (ρ := ρ) (c₀ := c₀) n).isConnected_iff_isPathConnected.1 ⟨⟨_, hx⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ hx _ (mem_connectedComponentIn hc₀Q)
  set σ : 𝕀 → ℂ := fun t => paraPush r (γ t) with hσ
  have hσc : Continuous σ := (continuous_paraPush hr).comp γ.continuous
  have hσQ : ∀ t, σ t ∈ Q := fun t => F.paraPush_mem hW hr (connectedComponentIn_subset _ _ (hγ t))
  have hσG : ∀ t, eG (σ t) < r := fun t => by
    have h3 := greenM_paraPush_le hr (γ t)
    rw [greenM_eq_two_mul] at h3
    have h4 := Real.log_pos hr
    exact (Real.lt_log_iff_exp_lt (by linarith)).1 (by show green_function (paraPush r (γ t)) 0 < Real.log r; linarith)
  have hdom : ∀ t, (σ t, dynRay (σ t) ξ r) ∈ famDom Γ ρ n := fun t => (F.dynRay_mem_famDom_iff (hσQ t).1 (hσG t)).2 hang
  have hrayc : Continuous fun t => dynRay (σ t) ξ r :=
    continuousOn_dynRay.comp_continuous (f := fun t => (σ t, ξ, r)) (by fun_prop) fun t => hσG t
  have hmap : Continuous fun t => (σ t, σ t, dynRay (σ t) ξ r) := hσc.prodMk (hσc.prodMk hrayc)
  -- the relation is locally constant on the path
  set T : Set 𝕀 := {t | dynRay (σ t) ξ r ∈ famPiece Γ ρ n (σ t) (σ t)} with hT
  have hTo : IsOpen T := isOpen_iff_mem_nhds.2 fun t ht => by
    exact (hmap.tendsto t).eventually (F.mem_piece_eventually (hσQ t).1 hρ ht)
  have hTc : IsClosed T := ⟨isOpen_iff_mem_nhds.2 fun t ht => by
    exact (hmap.tendsto t).eventually (F.not_mem_piece_eventually (hσQ t).1 hρ (hσQ t).2 (hσQ t).2 (hdom t) ht)⟩
  have h0 : (0 : 𝕀) ∈ T := by
    have e : σ 0 = paraRay ξ r := by
      show paraPush r (γ 0) = _
      rw [γ.source]; exact paraPush_of_greenM_le hr (greenM_paraRay hr).le
    show dynRay (σ 0) ξ r ∈ famPiece Γ ρ n (σ 0) (σ 0)
    rw [e, dynRay_paraRay hr]
    exact mem_connectedComponentIn hxQ.2
  have h1T : (1 : 𝕀) ∈ T := by rw [IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨0, h0⟩]; exact mem_univ _
  have e : σ 1 = c₀ := by
    show paraPush r (γ 1) = _
    rw [γ.target]; exact paraPush_of_greenM_le hr (by rw [greenM_eq_zero_iff.2 hc₀]; exact (Real.log_pos hr).le)
  have h1T : dynRay (σ 1) ξ r ∈ famPiece Γ ρ n (σ 1) (σ 1) := h1T
  rwa [e] at h1T

/-- **The count outside `K`.** -/
theorem encard_famParaPiece_le (F : GraphFamily W Γ Θ) (hW : RayClosed W) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) {n k : ℕ} {D : ℕ∞}
    (hD : ∀ v, {z ∈ famPiece Γ ρ n c₀ c₀ | (fc c₀)^[k] z = v}.encard ≤ D) (w : ℂ) :
    {c ∈ famParaPiece Γ ρ W n c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤ D := by
  have hG : eG c₀ = 1 := by
    unfold eG; rw [(green_function_eq_zero_iff_mem_K c₀ 0).2 (zero_mem_K hc₀), Real.exp_zero]
  have hOm : ∀ {x}, x ∉ MandelbrotSet → PhiMExt x ∈ Omc c₀ := fun {x} hx => by
    rw [Omc_eq_of_mem hc₀]; exact one_lt_norm_phiMExt hx
  refine le_trans ?_ (hD (psiU c₀ w))
  refine encard_le_encard_of_injOn (f := fun x => psiU c₀ (PhiMExt x)) ?_ ?_
  · rintro x ⟨hx, hxM, rfl⟩
    have hxQ := connectedComponentIn_subset _ _ hx
    obtain ⟨ξ, r, hr, rfl⟩ := exists_eq_paraRay hxM
    have hr' : eG c₀ < r := by rwa [hG]
    refine ⟨?_, ?_⟩
    · show psiU c₀ (PhiMExt (paraRay ξ r)) ∈ _
      rw [phiMExt_paraRay hr]
      exact F.ray_mem_famPiece hW hρ hc₀ hr hx
    · show (fc c₀)^[k] (psiU c₀ (PhiMExt (paraRay ξ r))) = psiU c₀ (PhiMExt (paraRay ξ r) ^ 2 ^ k)
      rw [phiMExt_paraRay hr]
      refine (iterate_dynRay c₀ k ξ r hr').trans ?_
      show psiU c₀ (paraRayPt (2 ^ k * ξ) (r ^ 2 ^ k)) = _
      congr 1
      unfold paraRayPt
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      congr 2; ring
  · rintro x ⟨hx, hxM, -⟩ x' ⟨hx', hxM', -⟩ e
    exact phiMExt_injOn hxM hxM' (psiU_injOn (hOm hxM) (hOm hxM') e)

end GraphFamily

/-! ## The degree of an iterate on a piece -/

/-- The number of the `i < k` such that the piece of depth `N + k - i` of `f^i(x)` contains the critical point. -/
def critCount (B : PuzzleBase c) (N k : ℕ) (x : ℂ) : ℕ := open scoped Classical in
  ∑ i ∈ Finset.range k, if (0 : ℂ) ∈ B.piece (N + k - i) ((fc c)^[i] x) then 1 else 0

lemma critCount_succ (B : PuzzleBase c) (N k : ℕ) (x : ℂ) : critCount B N (k + 1) x =
    critCount B N k (fc c x) + open scoped Classical in if (0 : ℂ) ∈ B.piece (N + k + 1) x then 1 else 0 := by
  unfold critCount
  rw [Finset.sum_range_succ']
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show N + (k + 1) - (i + 1) = N + k - i by omega, Function.iterate_succ_apply]

/-- **The degree of `f^k` on a piece.** -/
theorem encard_iterate_fibre_le (B : PuzzleBase c)
    (hinj : ∀ n x, x ∈ B.domain (n + 1) → (0 : ℂ) ∉ B.piece (n + 1) x → InjOn (fc c) (B.piece (n + 1) x)) (N : ℕ) :
    ∀ k x, x ∈ B.domain (N + k) → ∀ v, {z ∈ B.piece (N + k) x | (fc c)^[k] z = v}.encard ≤ ((2 ^ critCount B N k x : ℕ) : ℕ∞) := by
  intro k
  induction k with
  | zero =>
    intro x _ v
    have h1 : {z | z ∈ B.piece (N + 0) x ∧ (fc c)^[0] z = v} ⊆ {v} := fun z hz => hz.2
    simpa [critCount] using (encard_le_encard h1).trans (encard_singleton v).le
  | succ k ih =>
    intro x hx v
    have hx' : x ∈ B.domain (N + k + 1) := hx
    have hfx : fc c x ∈ B.domain (N + k) := by rw [B.domain_succ] at hx'; exact hx'
    set S : Set ℂ := {z | z ∈ B.piece (N + (k + 1)) x ∧ (fc c)^[k + 1] z = v} with hS
    set S' : Set ℂ := {z | z ∈ B.piece (N + k) (fc c x) ∧ (fc c)^[k] z = v} with hS'
    have hmaps : ∀ z ∈ S, fc c z ∈ S' := fun z hz => by
      have h1 : z ∈ B.piece (N + k + 1) x := hz.1
      have h2 := mem_image_of_mem (fc c) h1
      rw [B.image_piece_succ hx'] at h2
      exact ⟨h2, by rw [← Function.iterate_succ_apply]; exact hz.2⟩
    have hih := ih (fc c x) hfx v
    rw [critCount_succ]
    split_ifs with h0
    · -- two preimages
      have hex : ∀ w : ℂ, ∃ q : ℂ, q ^ 2 = w - c := fun w => ⟨(w - c) ^ (2⁻¹ : ℂ), Complex.cpow_ofNat_inv_pow _ 2⟩
      choose q hq using hex
      have hsub : S ⊆ q '' S' ∪ (fun w => -q w) '' S' := fun z hz => by
        have h1 : z ^ 2 = q (fc c z) ^ 2 := by rw [hq, fc_eq]; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
        · exact Or.inl ⟨_, hmaps z hz, h.symm⟩
        · exact Or.inr ⟨_, hmaps z hz, h.symm⟩
      calc S.encard ≤ (q '' S').encard + ((fun w => -q w) '' S').encard := (encard_le_encard hsub).trans (encard_union_le _ _)
        _ ≤ S'.encard + S'.encard := add_le_add (encard_image_le _ _) (encard_image_le _ _)
        _ ≤ ((2 ^ critCount B N k (fc c x) : ℕ) : ℕ∞) + ((2 ^ critCount B N k (fc c x) : ℕ) : ℕ∞) := add_le_add hih hih
        _ = _ := by rw [← Nat.cast_add]; congr 1; ring
    · rw [add_zero]
      exact (encard_le_encard_of_injOn hmaps ((hinj (N + k) x hx' h0).mono fun z hz => hz.1)).trans hih

/-- The piece over the piece of the critical value contains the critical point. -/
lemma zero_mem_piece (B : PuzzleBase c) {n : ℕ} {z : ℂ} (hz : z ∈ B.domain (n + 1)) (h : c ∈ B.piece n (fc c z)) :
    (0 : ℂ) ∈ B.piece (n + 1) z := by
  rw [← B.image_piece_succ hz] at h
  obtain ⟨x, hx, e⟩ := h
  have : x = 0 := by
    rw [fc_eq] at e
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination e)
  exact this ▸ hx

namespace GraphFamily

variable {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop}

/-- **`f_c` is injective on a piece without the critical point.** -/
theorem injOn_piece (F : GraphFamily W Γ Θ) (hc : c ∈ W) (hρ : 0 < ρ) {n : ℕ} (hcn : (c, c) ∈ famDom Γ ρ n) {x : ℂ}
    (h0 : (0 : ℂ) ∉ (F.base hc hρ).piece (n + 1) x) : InjOn (fc c) ((F.base hc hρ).piece (n + 1) x) := by
  set B := F.base hc hρ
  intro z hz z' hz' e
  rcases fc_eq_fc_iff.1 e with rfl | rfl
  · rfl
  exfalso
  have hzD := B.piece_subset_domain _ _ hz'
  rw [← B.piece_eq_of_mem hz'] at h0 hz
  exact h0 (zero_mem_piece B hzD (F.value_mem_piece hc hρ hcn hz))

/-- **The count outside `K`, with the degree.** If the critical value is in all the domains, `Φ_M(c)^(2^k) = w` has at most `2^v` solutions in
`𝒫_{N+k} ∖ M`, where `v` is the number of the pieces on the orbit of `P_{N+k}(c₀)`, down to the depth `N + 1`, that contain the critical point. -/
theorem encard_famParaPiece_le_critCount (F : GraphFamily W Γ Θ) (hW : RayClosed W) (hρ : 0 < ρ) (hc₀ : c₀ ∈ MandelbrotSet) (hcW : c₀ ∈ W)
    (hcn : ∀ n, (c₀, c₀) ∈ famDom Γ ρ n) (N k : ℕ) (w : ℂ) :
    {c ∈ famParaPiece Γ ρ W (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤ ((2 ^ critCount (F.base hcW hρ) N k c₀ : ℕ) : ℕ∞) :=
  F.encard_famParaPiece_le hW hρ hc₀ (encard_iterate_fibre_le (F.base hcW hρ) (fun n _ _ h0 => F.injOn_piece hcW hρ (hcn n) h0) N k c₀ (hcn (N + k))) w

end GraphFamily

/-! ## The star over a wake -/

namespace AlphaPair

/-- **The stars over the wake of a pair are a family of graphs.** -/
theorem family (H : AlphaPair a b p y) (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) :
    GraphFamily (wake a b y) (alphaGraph a p) (StarAngle a) := (starFamily a H.pair.hp).mono (isOpen_wake H.land₁ H.land₂) hstar

lemma rayClosed (H : AlphaPair a b p y) : RayClosed (wake a b y) := fun ξ r r' hr hr' h => by
  obtain ⟨ξ', t, h1, h2, ht, e⟩ := H.exists_paraRay h (paraRay_mem hr)
  obtain ⟨-, n, hn⟩ := (paraRay_eq_iff' ht hr).1 e
  rw [← (paraRay_eq_iff' hr' hr').2 ⟨rfl, n, hn⟩]
  exact paraSector_subset_wake H.pair.lt H.pair.len (mem_mandelbrot_of_tendsto H.land₁) ⟨(ξ', r'), ⟨⟨h1, h2⟩, hr'⟩, rfl⟩

/-- The points of `𝒯_n` on a dynamical ray. -/
lemma dynRay_mem_jointDom_iff (hS : ∃ E α, Star c a p E α) {n : ℕ} {φ s : ℝ} (hs : eG c < s) :
    (c, dynRay c φ s) ∈ jointDom a p ρ n ↔ 2 ^ n * Real.log s < ρ ∧ ¬ StarAngle a (2 ^ n * φ) := by
  obtain ⟨E, α, h⟩ := hS
  have h1 : eG c < s ^ 2 ^ n := hs.trans_le (le_self_pow₀ ((one_le_eG c).trans hs.le) (by positivity))
  unfold jointDom
  simp only [mem_ofPred_eq]
  rw [iterate_dynRay c n _ _ hs, green_dynRay h1, h.dynRay_mem_graph h1, Real.log_pow]
  push_cast
  rfl

variable (H : AlphaPair a b p y)
include H

lemma isOpen_paraPiece (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) (n : ℕ) : IsOpen (paraPiece a p ρ (wake a b y) n c₀) :=
  (H.family hstar).isOpen_famParaPiece n

/-- `𝒫_n` is closed in `Q_n`. -/
lemma mem_paraPiece_of_closure (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) {n : ℕ} (hx : c ∈ closure (paraPiece a p ρ (wake a b y) n c₀))
    (hc : c ∈ paraDom a p ρ (wake a b y) n) : c ∈ paraPiece a p ρ (wake a b y) n c₀ := (H.family hstar).mem_famParaPiece_of_closure hx hc

end AlphaPair

/-- **The count outside `K`, with the degree.** If the critical value is in all the domains, `Φ_M(c)^(2^k) = w` has at most `2^v` solutions in
`𝒫_{N+k} ∖ M`, where `v` is the number of the pieces on the orbit of `P_{N+k}(c₀)`, down to the depth `N + 1`, that contain the critical point. -/
theorem AlphaPair.encard_paraPiece_le_critCount (H : AlphaPair a b p y) (hstar : ∀ c ∈ wake a b y, ∃ E α, Star c a p E α) (hρ : 0 < ρ)
    (hc₀ : c₀ ∈ MandelbrotSet) (hcW : c₀ ∈ wake a b y) {E : ℕ → ℝ → ℂ} {α : ℂ} (h : Star c₀ a p E α) (hcn : ∀ n, (c₀, c₀) ∈ jointDom a p ρ n) (N k : ℕ) (w : ℂ) :
    {c ∈ paraPiece a p ρ (wake a b y) (N + k) c₀ | c ∉ MandelbrotSet ∧ PhiMExt c ^ 2 ^ k = w}.encard ≤
      ((2 ^ critCount (h.base H.pair.hp hρ) N k c₀ : ℕ) : ℕ∞) :=
  (H.family hstar).encard_famParaPiece_le_critCount H.rayClosed hρ hc₀ hcW hcn N k w

end

end MLC.Quadratic

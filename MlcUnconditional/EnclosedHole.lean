import MlcUnconditional.HoleBetween
import MlcUnconditional.Tripods

/-!
# Two disjoint perpendiculars of different classes enclose holes on both sides

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

Let `A`, `B` be disjoint embedded perpendiculars between the holes `K₁`, `K₂` of a bounded plane domain `Y`, and `C = K₁ ∪ K₂ ∪ A ∪ B`.

* `isCompact_arc_union`, `isPreconnected_arc_union`: a perpendicular with its two holes is compact and connected.
* `side_up`: if points of `D` come near a point of a half circle from outside, then the free rectangle next to it is over `D`.
* **`sameClass_of_component`**: if a component of the complement of `C` contains no point outside `Y`, then `A` and `B` belong to one class.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

open PolarChart

variable {L M L' M' : Seg} {x y x' y' : ℝ} {Q : ℂ → ℂ} {𝓛 : Set Seg} {K₁ K₂ : Set ℂ}

lemma isPreconnected_geod (h : x ≠ y) : IsPreconnected (geod x y) := by
  -- an image of the half circle around `0`
  wlog hxy : x < y generalizing x y
  · rw [geod_symm]; exact this h.symm (lt_of_le_of_ne (not_lt.1 hxy) h.symm)
  have hr : 0 < (y - x) / 2 := by linarith
  have e : geod x y = (fun z => (((x + y) / 2 : ℝ) : ℂ) + z) '' halfCircle 0 ((y - x) / 2) := by
    ext z; constructor
    · intro hz
      have h1 := dist_of_mem_geod hz hxy
      refine ⟨z - ((x + y) / 2 : ℝ), ⟨?_, ?_⟩, by ring⟩
      · rw [ofReal_zero, mem_sphere_zero_iff_norm, ← dist_eq_norm]; exact h1
      · have h2 : 0 < z.im := hz.1
        change 0 < (z - ((x + y) / 2 : ℝ) : ℂ).im
        rw [sub_im, ofReal_im, sub_zero]; exact h2
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      have h2' : 0 < w.im := h2
      rw [ofReal_zero, mem_sphere_zero_iff_norm] at h1
      have h3 : w.re ^ 2 + w.im ^ 2 = ((y - x) / 2) ^ 2 := by rw [← h1, ← normSq_eq_norm_sq, normSq_apply]; ring
      refine ⟨by rw [add_im, ofReal_im, zero_add]; exact h2', ?_⟩
      rw [add_re, ofReal_re, add_im, ofReal_im, zero_add]; linarith
  rw [e]
  exact (isArc_halfCircle hr).connected.image _ (by fun_prop)

lemma Perp.ne (h : Perp L M x y) : x ≠ y := by
  rintro rfl
  have h1 := h.harm
  have h2 : (x - L.a) * (x - L.b) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith [h.mem.1, h.mem.2]

/-- A closed geodesic. -/
def closedGeod (s t : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ (z.re - s) * (z.re - t) + z.im ^ 2 = 0}

lemma isCompact_closedGeod (s t : ℝ) : IsCompact (closedGeod s t) := by
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le continuous_const continuous_im).inter (isClosed_eq (by fun_prop) continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (((s + t) / 2 : ℝ) : ℂ)) (r := |t - s| / 2)).subset fun z hz => ?_
  rw [mem_closedBall]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Complex.dist_eq, ← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero]
  rw [div_pow, sq_abs]
  linarith [hz.2]

lemma mem_closedGeod {s t : ℝ} {z : ℂ} (h : z ∈ closedGeod s t) : z ∈ geod s t ∨ z = s ∨ z = t := by
  obtain ⟨h1, h2⟩ := h
  rcases eq_or_lt_of_le h1 with h3 | h3
  · right
    rw [← h3] at h2
    have h4 : (z.re - s) * (z.re - t) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact .inl (Complex.ext (by simpa using sub_eq_zero.1 h5) (by simpa using h3.symm))
    · exact .inr (Complex.ext (by simpa using sub_eq_zero.1 h5) (by simpa using h3.symm))
  · exact .inl ⟨h3, h2⟩

/-- A sequence that comes near a compact set has a subsequence with a limit in it. -/
lemma exists_limit_in {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) {w : ℕ → ℂ} (h : Tendsto (fun n => infDist (w n) K) atTop (𝓝 0)) : ∃ k ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 k) := by
  choose b hb hbd using fun n => hK.exists_infDist_eq_dist hne (w n)
  obtain ⟨k, hk, φ, hφ, hlim⟩ := hK.tendsto_subseq hb
  refine ⟨k, hk, φ, hφ, ?_⟩
  have h1 : Tendsto (fun n => dist (w (φ n)) (b (φ n))) atTop (𝓝 0) := (h.comp hφ.tendsto_atTop).congr fun n => hbd _
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (b (φ n)) _) ?_)
  have h2 := h1.add (tendsto_iff_dist_tendsto_zero.1 hlim)
  rw [add_zero] at h2
  exact h2

/-- **A perpendicular with its two holes is compact.** -/
theorem isCompact_arc_union (hQ : ContinuousOn Q upper) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (n₁ : K₁.Nonempty) (n₂ : K₂.Nonempty) (hx : x ∈ limitSet Q K₁) (hy : y ∈ limitSet Q K₂) : IsCompact (Q '' geod x y ∪ (K₁ ∪ K₂)) := by
  refine IsSeqCompact.isCompact fun w hw => ?_
  by_cases hfr : ∃ᶠ n in atTop, w n ∈ K₁ ∪ K₂
  · obtain ⟨φ, hφ, h2⟩ := Filter.extraction_of_frequently_atTop hfr
    obtain ⟨z, hz, ψ, hψ, h3⟩ := (hK₁.union hK₂).tendsto_subseq h2
    exact ⟨z, .inr hz, φ ∘ ψ, hφ.comp hψ, h3⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.not_frequently.1 hfr)
  have h1 : ∀ n, w (n + N) ∈ Q '' geod x y := fun n => (hw _).resolve_right (hN _ (by omega))
  choose s hs hsw using h1
  have hshift : StrictMono fun n : ℕ => n + N := fun a b hab => Nat.add_lt_add_right hab N
  obtain ⟨s₀, hs₀, φ, hφ, hlim⟩ := (isCompact_closedGeod x y).tendsto_subseq (x := s) fun n => ⟨(hs n).1.le, (hs n).2⟩
  have hend : ∀ {e : ℝ} {K : Set ℂ}, IsCompact K → K.Nonempty → e ∈ limitSet Q K → s₀ = (e : ℂ) → ∃ k ∈ K, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (w ∘ ψ) atTop (𝓝 k) := by
    intro e K hK hKne he h0
    have h2 : Tendsto (fun n => s (φ n)) atTop (𝓝[upper] (e : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨h0 ▸ hlim, .of_forall fun n => (hs _).1⟩
    have h3 : Tendsto (fun n => infDist (w (φ n + N)) K) atTop (𝓝 0) := ((show Tendsto _ _ _ from he).comp h2).congr fun n => by rw [Function.comp_apply, hsw]
    obtain ⟨k, hk, ψ, hψ, h4⟩ := exists_limit_in hK hKne h3
    exact ⟨k, hk, _, hshift.comp (hφ.comp hψ), h4⟩
  rcases mem_closedGeod hs₀ with h | h | h
  · refine ⟨Q s₀, .inl ⟨s₀, h, rfl⟩, _, hshift.comp hφ, ?_⟩
    exact (((hQ.continuousAt (isOpen_upper.mem_nhds h.1)).tendsto).comp hlim).congr fun n => hsw _
  · obtain ⟨k, hk, ψ, hψ, h4⟩ := hend hK₁ n₁ hx h
    exact ⟨k, .inr (.inl hk), ψ, hψ, h4⟩
  · obtain ⟨k, hk, ψ, hψ, h4⟩ := hend hK₂ n₂ hy h
    exact ⟨k, .inr (.inr hk), ψ, hψ, h4⟩

/-- A geodesic comes to its end. -/
lemma left_mem_closure_geod (hxy : x ≠ y) : (x : ℂ) ∈ closure (geod x y) := by
  have hc : Continuous fun θ : ℝ => (((x + y) / 2 : ℝ) : ℂ) + (((x - y) / 2 : ℝ) : ℂ) * exp (θ * I) := by fun_prop
  have h0 : (((x + y) / 2 : ℝ) : ℂ) + (((x - y) / 2 : ℝ) : ℂ) * exp ((0 : ℝ) * I) = x := by push_cast; simp; ring
  have hgeo : ∀ θ : ℝ, 0 < (x - y) / 2 * Real.sin θ → (((x + y) / 2 : ℝ) : ℂ) + (((x - y) / 2 : ℝ) : ℂ) * exp (θ * I) ∈ geod x y := fun θ hθ => by
    refine ⟨by rw [add_im, ofReal_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im]; exact hθ, ?_⟩
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im, add_re, ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re]
    linear_combination ((x - y) / 2) ^ 2 * Real.sin_sq_add_cos_sq θ
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hxy with h | h
  · have h1 : (0 : ℝ) ∈ closure (Ioo (-Real.pi) 0) := by rw [closure_Ioo (by linarith)]; exact ⟨by linarith, le_rfl⟩
    have h2 := image_closure_subset_closure_image hc (mem_image_of_mem _ h1)
    rw [h0] at h2
    refine closure_mono ?_ h2
    rintro _ ⟨θ, hθ, rfl⟩
    exact hgeo θ (mul_pos_of_neg_of_neg (by linarith) (Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1))
  · have h1 : (0 : ℝ) ∈ closure (Ioo 0 Real.pi) := by rw [closure_Ioo (by linarith)]; exact ⟨le_rfl, by linarith⟩
    have h2 := image_closure_subset_closure_image hc (mem_image_of_mem _ h1)
    rw [h0] at h2
    refine closure_mono ?_ h2
    rintro _ ⟨θ, hθ, rfl⟩
    exact hgeo θ (mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2))

lemma nonempty_geod (hxy : x ≠ y) : (geod x y).Nonempty := closure_nonempty_iff.1 ⟨_, left_mem_closure_geod hxy⟩

/-- The perpendicular comes to the hole. -/
lemma exists_limit_at_end (hK₁ : IsCompact K₁) (n₁ : K₁.Nonempty) (hxy : x ≠ y) (hx : x ∈ limitSet Q K₁) : (closure (Q '' geod x y) ∩ K₁).Nonempty := by
  -- points of the geodesic that tend to its end
  have hcl : (x : ℂ) ∈ closure (geod x y) := left_mem_closure_geod hxy
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  have h1 : Tendsto s atTop (𝓝[upper] (x : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => (hs n).1⟩
  obtain ⟨k, hk, φ, -, h2⟩ := exists_limit_in hK₁ n₁ ((show Tendsto _ _ _ from hx).comp h1)
  exact ⟨k, mem_closure_of_tendsto h2 (.of_forall fun n => ⟨_, hs _, rfl⟩), hk⟩

/-- **A perpendicular with its two holes is connected.** -/
theorem isPreconnected_arc_union (hQ : ContinuousOn Q upper) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (n₁ : K₁.Nonempty) (n₂ : K₂.Nonempty) (p₁ : IsPreconnected K₁) (p₂ : IsPreconnected K₂) (hxy : x ≠ y) (hx : x ∈ limitSet Q K₁) (hy : y ∈ limitSet Q K₂) : IsPreconnected (Q '' geod x y ∪ (K₁ ∪ K₂)) := by
  have hT : IsPreconnected (Q '' geod x y) := (isPreconnected_geod hxy).image _ (hQ.mono fun z hz => hz.1)
  obtain ⟨a, ha, ha'⟩ := exists_limit_at_end (Q := Q) hK₁ n₁ hxy hx
  obtain ⟨b, hb, hb'⟩ := exists_limit_at_end (Q := Q) hK₂ n₂ hxy.symm hy
  rw [geod_symm] at hb
  have h1 : IsPreconnected (Q '' geod x y ∪ {a, b}) := hT.subset_closure subset_union_left (union_subset subset_closure (by rintro z (rfl | rfl); exacts [ha, hb]))
  have h2 := (h1.union a (mem_union_right _ (mem_insert _ _)) ha' p₁).union b (mem_union_left _ (mem_union_right _ (mem_insert_of_mem _ rfl))) hb' p₂
  have e : Q '' geod x y ∪ {a, b} ∪ K₁ ∪ K₂ = Q '' geod x y ∪ (K₁ ∪ K₂) := by
    ext z; constructor
    · rintro (((h | rfl | rfl) | h) | h)
      exacts [.inl h, .inr (.inl ha'), .inr (.inr hb'), .inr (.inl h), .inr (.inr h)]
    · rintro (h | h | h)
      exacts [.inl (.inl (.inl h)), .inl (.inr h), .inr h]
  rwa [e] at h2

/-- **The free rectangle outside is over `D`.** -/
lemma side_up {A B D : Set ℂ} {ρ ρ' : ℝ} (c : PolarChart Q A B ρ ρ') (hcomp : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q v ∉ A ∪ B) → (∃ v ∈ F, Q v ∈ D) → ∀ v ∈ F, Q v ∈ D)
    {v : ℂ} (hv : v ∈ upper) (hvn : ‖v‖ = ρ) (hfr : ∃ᶠ u in 𝓝 v, ρ < ‖u‖ ∧ Q u ∈ D) : ∃ θ ∈ Ioo 0 Real.pi, ∃ᶠ s in 𝓝[>] ρ, Q (pt s θ) ∈ D := by
  have ha := arg_mem hv
  obtain ⟨α, hα0, hα1⟩ := exists_between ha.1
  obtain ⟨β, hβ0, hβ1⟩ := exists_between ha.2
  obtain ⟨ε, hε, -, hN⟩ := c.free_side hα0 hβ1
  -- a point of `D` in the rectangle
  have h1 : ∀ᶠ u in 𝓝 v, ρ < ‖u‖ → u ∈ rect ρ (ρ + ε) α β := by
    have h2 := eventually_mem_rect (𝓕 := 𝓝 v ⊓ 𝓟 {u | ρ < ‖u‖}) (u := id) hv (tendsto_id.mono_left inf_le_left) hvn (by linarith : ρ < ρ + ε) hα1 hβ0 (Filter.eventually_inf_principal.2 (.of_forall fun u hu => hu))
    exact Filter.eventually_inf_principal.1 h2
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := (hfr.and_eventually h1).exists
  have h3 := hcomp _ (isPreconnected_rect ρ (ρ + ε) α β) (rect_subset c.pos.le hα0 hβ1) (by
    rintro _ ⟨⟨s, φ⟩, ⟨hs, hφ⟩, rfl⟩
    exact hN s (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2]) hs.1.ne' φ hφ) ⟨u, hu3 hu1, hu2⟩
  refine ⟨arg v, ha, Filter.Eventually.frequently ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by linarith : ρ < ρ + ε)] with s hs
  exact h3 _ ⟨(s, arg v), ⟨hs, hα1.le, hβ0.le⟩, rfl⟩

/-- One component of the complement of the holes and the two arcs. -/
structure Between (Q : ℂ → ℂ) (Y K₁ K₂ A B D : Set ℂ) : Prop where
  comp : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q v ∉ A ∪ B) → (∃ v ∈ F, Q v ∈ D) → ∀ v ∈ F, Q v ∈ D
  inj : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q v ∈ D) → ∀ v ∈ F, ∀ w ∈ F, Q v = Q w → v = w
  off : Disjoint D A
  open_ : IsOpen D

lemma Between.symm {Y A B D : Set ℂ} (h : Between Q Y K₁ K₂ A B D) (hB : Disjoint D B) : Between Q Y K₁ K₂ B A D :=
  ⟨by rw [union_comm]; exact h.comp, h.inj, hB, h.open_⟩

/-- The marks of the two perpendiculars. -/
structure TwoPairs (Q : ℂ → ℂ) (𝓛 : Set Seg) (L M L' M' : Seg) : Prop where
  first : L ∈ 𝓛
  second : M ∈ 𝓛
  first' : L' ∈ 𝓛
  second' : M' ∈ 𝓛
  foreign : Foreign Q M L
  foreign' : Foreign Q M' L'
  all : ∀ N ∈ ({L, M, L', M'} : Set Seg), ∀ g : Moebius, IsDeck Q g → ∃ h : g.Fits N, Moebius.seg h ∈ 𝓛
  move : ∃ g : Moebius, IsDeck Q g ∧ ∃ h : g.Fits L', Moebius.seg h = L
  move' : ∃ g : Moebius, IsDeck Q g ∧ ∃ h : g.Fits M', Moebius.seg h = M

/-- A deck transformation that moves a mark onto another one has an inverse with this property. -/
lemma inv_moves (hG : GoodCover Q 𝓛) {N N' : Seg} (hN : N ∈ 𝓛) (hN' : N' ∈ 𝓛) {g : Moebius} (hg : IsDeck Q g) (h : g.Fits N') (e : Moebius.seg h = N) : ∃ h : g.inv.Fits N, Moebius.seg h = N' := by
  have h1 := h.ne (Moebius.left_mem N')
  exact hG.keeps _ hg.inv N hN N' hN' (g.onLine N'.a) (by rw [← e]; exact Moebius.left_mem _) (Moebius.den_inv_ne h1) (by rw [Moebius.onLine_inv h1]; exact Moebius.left_mem N')

lemma TwoPairs.symm (hG : GoodCover Q 𝓛) (h : TwoPairs Q 𝓛 L M L' M') : TwoPairs Q 𝓛 L' M' L M := by
  refine ⟨h.first', h.second', h.first, h.second, h.foreign', h.foreign, fun N hN => h.all N (by simp only [mem_insert_iff, mem_singleton_iff] at hN ⊢; tauto), ?_, ?_⟩
  · obtain ⟨g, hg, k, e⟩ := h.move; exact ⟨_, hg.inv, inv_moves hG h.first h.first' hg k e⟩
  · obtain ⟨g, hg, k, e⟩ := h.move'; exact ⟨_, hg.inv, inv_moves hG h.second h.second' hg k e⟩

/-- **If `D` comes near the first arc**, the two arcs are of one class. -/
theorem sameClass_of_touch {Y D : Set ℂ} (hG : GoodCover Q 𝓛) (h : TwoPairs Q 𝓛 L M L' M') (hp : Perp L M x y) (hp' : Perp L' M' x' y') (hi : InjOn Q (geod x y)) (hi' : InjOn Q (geod x' y')) (hdis : Disjoint (Q '' geod x y) (Q '' geod x' y'))
    (hD : Between Q Y K₁ K₂ (Q '' geod x y) (Q '' geod x' y') D) (ht : (closure D ∩ Q '' geod x y).Nonempty) :
    ∃ f : Moebius, IsDeck Q f ∧ ∃ (h : f.Fits L') (h' : f.Fits M'), Moebius.seg h = L ∧ Moebius.seg h' = M := by
  obtain ⟨g₁, hg₁, h₁, e₁⟩ := h.move
  obtain ⟨g₂, hg₂, h₂, e₂⟩ := h.move'
  have hallL := h.all L' (by simp)
  have hallM := h.all M' (by simp)
  obtain ⟨k₁, k₁m⟩ := hallM g₁ hg₁
  obtain ⟨k₂, k₂m⟩ := hallL g₂ hg₂
  have hfs := h.foreign.symm hG h.second h.first
  have hfs' := h.foreign'.symm hG h.second' h.first'
  obtain ⟨c₁, -⟩ := exists_chart hG h.first h.second h.first' h.second' h.foreign h.foreign' hg₁ h₁ e₁ k₁ k₁m hp hp' hi hi' hdis
  have hiS : InjOn Q (geod y x) := by rw [geod_symm]; exact hi
  have hiS' : InjOn Q (geod y' x') := by rw [geod_symm]; exact hi'
  have hdS : Disjoint (Q '' geod y x) (Q '' geod y' x') := by rw [geod_symm, geod_symm (s := y')]; exact hdis
  obtain ⟨c₂, -⟩ := exists_chart hG h.second h.first h.second' h.first' hfs hfs' hg₂ h₂ e₂ k₂ k₂m hp.symm hp'.symm hiS hiS' hdS
  -- a point of the arc near which there are points over `D`
  obtain ⟨_, htD, z, hz, rfl⟩ := ht
  have hzu : z ∈ upper := hz.1
  have hfr : ∃ᶠ w in 𝓝 z, w ∈ upper ∧ Q w ∈ D := by
    intro hev
    -- the image of a neighbourhood is a neighbourhood
    have h1 : (𝓝 z).map Q = 𝓝 (Q z) := (((hG.cover.holo.analyticOnNhd isOpen_upper) z hzu).hasStrictDerivAt).map_nhds_eq (hG.ne z hzu)
    have h2 : Q '' {w | w ∈ upper ∧ Q w ∉ D} ∈ 𝓝 (Q z) := by
      rw [← h1]
      refine Filter.mem_map.2 ?_
      filter_upwards [hev, isOpen_upper.mem_nhds hzu] with w hw hwu
      exact ⟨w, ⟨hwu, fun h => hw ⟨hwu, h⟩⟩, rfl⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hwD⟩ := mem_closure_iff_nhds.1 htD _ h2
    exact hw.2 hwD
  have hcinv : ∀ N : Seg, ContinuousAt (toMark N).inv.onPlane z := fun N => (continuousOn_onPlane _).continuousAt (isOpen_upper.mem_nhds hzu)
  have hinvu : ∀ (N : Seg) {w : ℂ}, w ∈ upper → (toMark N).inv.onPlane w ∈ upper := fun N {w} hw => Moebius.onPlane_im hw
  have hnz : ∀ {w : ℂ}, w ∈ upper → Q w ∈ D → ‖(toMark L).inv.onPlane w‖ ≠ markRadius L x := fun {w} hw hwD hn => by
    have h1 := (norm_perp hp (hinvu L hw)).1 hn
    rw [toMark_right hw] at h1
    exact disjoint_left.1 hD.off hwD ⟨w, h1, rfl⟩
  have hchart : ∀ N : Seg, ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, (Q ∘ (toMark N).onPlane) v ∉ Q '' geod x y ∪ Q '' geod x' y') → (∃ v ∈ F, (Q ∘ (toMark N).onPlane) v ∈ D) → ∀ v ∈ F, (Q ∘ (toMark N).onPlane) v ∈ D :=
    fun N F hF hFu hFA ⟨v, hv, hvD⟩ w hw => hD.comp ((toMark N).onPlane '' F) (hF.image _ ((continuousOn_onPlane _).mono hFu)) (by rintro _ ⟨u, hu, rfl⟩; exact Moebius.onPlane_im (hFu hu)) (by rintro _ ⟨u, hu, rfl⟩; exact hFA u hu) ⟨_, ⟨v, hv, rfl⟩, hvD⟩ _ ⟨w, hw, rfl⟩
  have hor : (∃ᶠ w in 𝓝 z, (w ∈ upper ∧ Q w ∈ D) ∧ markRadius L x < ‖(toMark L).inv.onPlane w‖) ∨ ∃ᶠ w in 𝓝 z, (w ∈ upper ∧ Q w ∈ D) ∧ ‖(toMark L).inv.onPlane w‖ < markRadius L x := by
    rw [← Filter.frequently_or_distrib]
    refine hfr.mono fun w hw => ?_
    rcases lt_or_gt_of_ne (hnz hw.1 hw.2) with h1 | h1
    exacts [.inr ⟨hw, h1⟩, .inl ⟨hw, h1⟩]
  rcases hor with hup | hdown
  · -- outside in the first chart
    have h1 : ∃ᶠ v in 𝓝 ((toMark L).inv.onPlane z), markRadius L x < ‖v‖ ∧ (Q ∘ (toMark L).onPlane) v ∈ D :=
      (hcinv L).tendsto.frequently (hup.mono fun w hw => ⟨hw.2, by rw [Function.comp_apply, toMark_right hw.1.1]; exact hw.1.2⟩)
    obtain ⟨θ, hθ, hside⟩ := side_up c₁ (hchart L) (hinvu L hzu) ((norm_perp hp (hinvu L hzu)).2 (by rw [toMark_right hzu]; exact hz)) h1
    exact sameClass_of_side hG h.first h.second h.first' h.second' h.foreign h.foreign' hallL hallM hg₁ hg₂ h₁ e₁ h₂ e₂ hp hp' hi hi' hdis hD.comp hD.inj hθ hside
  · -- inside in the first chart is outside in the second one
    obtain ⟨a1, a2, a3, a4⟩ := hp.ends
    obtain ⟨b1, b2, b3, b4⟩ := hp.symm.ends
    obtain ⟨s1, s1'⟩ := Moebius.comp_step (m := (toMark M).inv) (g := toMark L) ⟨a1, a2⟩ (Moebius.inv_step ⟨b3, b4⟩)
    obtain ⟨s2, s2'⟩ := Moebius.comp_step (m := (toMark M).inv) (g := toMark L) ⟨a3, a4⟩ (Moebius.inv_step ⟨b1, b2⟩)
    have h1 : ∃ᶠ v in 𝓝 ((toMark M).inv.onPlane z), markRadius M y < ‖v‖ ∧ (Q ∘ (toMark M).onPlane) v ∈ D := by
      refine (hcinv M).tendsto.frequently (hdown.mono fun w hw => ⟨?_, by rw [Function.comp_apply, toMark_right hw.1.1]; exact hw.1.2⟩)
      have h2 := (norm_side (markRadius_pos hp.mem) (markRadius_pos hp.symm.mem) s1 s2 s1' s2' (hinvu L hw.1.1)).2 hw.2
      rwa [Moebius.onPlane_comp (hinvu L hw.1.1), toMark_right hw.1.1] at h2
    have hchart' := hchart M
    rw [geod_symm, geod_symm (s := x')] at hchart'
    obtain ⟨θ, hθ, hside⟩ := side_up c₂ hchart' (hinvu M hzu) ((norm_perp hp.symm (hinvu M hzu)).2 (by rw [toMark_right hzu, geod_symm]; exact hz)) h1
    have hc := hD.comp
    rw [geod_symm, geod_symm (s := x')] at hc
    obtain ⟨f, hf, f1, f2, r1, r2⟩ := sameClass_of_side hG h.second h.first h.second' h.first' hfs hfs' hallM hallL hg₂ hg₁ h₂ e₂ h₁ e₁ hp.symm hp'.symm hiS hiS' hdS hc hD.inj hθ hside
    exact ⟨f, hf, f2, f1, r2, r1⟩

/-- **Two disjoint perpendiculars of different classes enclose holes on both sides.** If a component of the complement of the two holes and the two arcs lies in the domain, the arcs are of one class. -/
theorem sameClass_of_component {P₀ : ℂ → ℂ} {Y : Set ℂ} (hP : IsDiscCov P₀ (ball 0 1) Y) (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) (hG : GoodCover (P₀ ∘ uncayley) 𝓛) (h : TwoPairs (P₀ ∘ uncayley) 𝓛 L M L' M')
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (n₁ : K₁.Nonempty) (n₂ : K₂.Nonempty) (p₁ : IsPreconnected K₁) (p₂ : IsPreconnected K₂) (f₁ : IsPreconnected K₁ᶜ) (f₂ : IsPreconnected K₂ᶜ) (hKK : Disjoint K₁ K₂) (hKY₁ : Disjoint K₁ Y) (hKY₂ : Disjoint K₂ Y)
    (hp : Perp L M x y) (hp' : Perp L' M' x' y') (hi : InjOn (P₀ ∘ uncayley) (geod x y)) (hi' : InjOn (P₀ ∘ uncayley) (geod x' y')) (hdis : Disjoint ((P₀ ∘ uncayley) '' geod x y) ((P₀ ∘ uncayley) '' geod x' y'))
    (hx : x ∈ limitSet (P₀ ∘ uncayley) K₁) (hy : y ∈ limitSet (P₀ ∘ uncayley) K₂) (hx' : x' ∈ limitSet (P₀ ∘ uncayley) K₁) (hy' : y' ∈ limitSet (P₀ ∘ uncayley) K₂)
    {w : ℂ} (hw : w ∉ K₁ ∪ K₂ ∪ ((P₀ ∘ uncayley) '' geod x y ∪ (P₀ ∘ uncayley) '' geod x' y')) (hDY : connectedComponentIn (K₁ ∪ K₂ ∪ ((P₀ ∘ uncayley) '' geod x y ∪ (P₀ ∘ uncayley) '' geod x' y'))ᶜ w ⊆ Y) :
    ∃ f : Moebius, IsDeck (P₀ ∘ uncayley) f ∧ ∃ (h : f.Fits L') (h' : f.Fits M'), Moebius.seg h = L ∧ Moebius.seg h' = M := by
  have hinj' := fun {D F : Set ℂ} (h1 : IsOpen D) (h2 : IsSimplyConnected D) (h3 : D ⊆ Y) (h4 : IsPreconnected F) (h5 : F ⊆ upper) (h6 : ∀ v ∈ F, (P₀ ∘ uncayley) v ∈ D) {v w : ℂ} (hv : v ∈ F) (hw : w ∈ F) => eq_of_connected hP hY h1 h2 h3 h4 h5 h6 hv hw
  have hmaps := hP.halfPlane.2.1
  generalize P₀ ∘ uncayley = Q at *
  have hQc : ContinuousOn Q upper := hG.cover.holo.continuousOn
  set A := Q '' geod x y with hA
  set B := Q '' geod x' y' with hB
  set C := K₁ ∪ K₂ ∪ (A ∪ B) with hC
  have hCe : C = (A ∪ (K₁ ∪ K₂)) ∪ (B ∪ (K₁ ∪ K₂)) := by ext z; simp only [hC, mem_union]; tauto
  have hCc : IsCompact C := by rw [hCe]; exact (isCompact_arc_union hQc hK₁ hK₂ n₁ n₂ hx hy).union (isCompact_arc_union hQc hK₁ hK₂ n₁ n₂ hx' hy')
  have hCp : IsPreconnected C := by
    obtain ⟨a, ha⟩ := n₁
    rw [hCe]
    exact (isPreconnected_arc_union hQc hK₁ hK₂ ⟨a, ha⟩ n₂ p₁ p₂ hp.ne hx hy).union a (.inr (.inl ha)) (.inr (.inl ha)) (isPreconnected_arc_union hQc hK₁ hK₂ ⟨a, ha⟩ n₂ p₁ p₂ hp'.ne hx' hy')
  have hCne : C.Nonempty := by obtain ⟨a, ha⟩ := n₁; exact ⟨a, .inl (.inl ha)⟩
  set D := connectedComponentIn Cᶜ w with hD
  have hDo : IsOpen D := hCc.isClosed.isOpen_compl.connectedComponentIn
  have hDC : ∀ z ∈ D, z ∉ C := fun z hz => connectedComponentIn_subset _ _ hz
  have hDs := isSimplyConnected_component hCc hCp hCne hw (hYb.subset hDY)
  have hB' : Between Q Y K₁ K₂ A B D := by
    refine ⟨fun F hF hFu hFA ⟨v, hv, hvD⟩ u hu => ?_, fun F hF hFu hFD v hv u hu e => hinj' hDo hDs hDY hF hFu hFD hv hu e, disjoint_left.2 fun z hz hzA => hDC z hz (.inr (.inl hzA)), hDo⟩
    have h1 : Q '' F ⊆ D := Plane.subset_of_meets (hF.image _ (hQc.mono hFu)) (disjoint_left.2 (by
      rintro _ ⟨a, ha, rfl⟩ ((h2 | h2) | h2)
      · exact disjoint_left.1 hKY₁ h2 (hmaps (hFu ha))
      · exact disjoint_left.1 hKY₂ h2 (hmaps (hFu ha))
      · exact hFA a ha h2)) ⟨_, ⟨v, hv, rfl⟩, hvD⟩
    exact h1 ⟨u, hu, rfl⟩
  -- `D` comes near one of the arcs
  have htouch : (closure D ∩ (A ∪ B)).Nonempty := by
    by_contra hno
    have hfull := Plane.isPreconnected_compl_union hK₁.isClosed hK₂.isClosed hKK f₁ f₂
    have h1 : (K₁ ∪ K₂)ᶜ ⊆ D := by
      refine hfull.subset_of_closure_inter_subset hDo ⟨w, fun h => hw (.inl h), mem_connectedComponentIn hw⟩ ?_
      rintro z ⟨hz, hzK⟩
      have hzC : z ∉ C := fun h => h.elim hzK fun h => hno ⟨z, hz, h⟩
      have h2 : IsPreconnected (insert z D) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
      have h3 : insert z D ⊆ D := Plane.subset_of_meets h2 (disjoint_left.2 (by rintro u (rfl | hu); exacts [hzC, hDC u hu])) ⟨w, mem_insert_of_mem _ (mem_connectedComponentIn hw), mem_connectedComponentIn hw⟩
      exact h3 (mem_insert _ _)
    -- but the arc is off the holes
    obtain ⟨z, hz⟩ : (geod x y).Nonempty := by
      by_contra he
      have h2 := exists_limit_at_end (Q := Q) hK₁ n₁ hp.ne hx
      rw [not_nonempty_iff_eq_empty.1 he, image_empty, closure_empty, empty_inter] at h2
      exact not_nonempty_empty h2
    refine hDC _ (h1 ?_) (.inr (.inl ⟨z, hz, rfl⟩))
    rintro (h2 | h2)
    · exact disjoint_left.1 hKY₁ h2 (hmaps hz.1)
    · exact disjoint_left.1 hKY₂ h2 (hmaps hz.1)
  obtain ⟨t, ht, htA | htB⟩ := htouch
  · exact sameClass_of_touch hG h hp hp' hi hi' hdis hB' ⟨t, ht, htA⟩
  · obtain ⟨f, hf, k, k', e, e'⟩ := sameClass_of_touch hG (h.symm hG) hp' hp hi' hi hdis.symm (hB'.symm (disjoint_left.2 fun z hz hzB => hDC z hz (.inr (.inr hzB)))) ⟨t, ht, htB⟩
    obtain ⟨q, hq⟩ := inv_moves hG h.first' h.first hf k e
    obtain ⟨q', hq'⟩ := inv_moves hG h.second' h.second hf k' e'
    exact ⟨_, hf.inv, q, q', hq, hq'⟩

end

end MLC.Waves

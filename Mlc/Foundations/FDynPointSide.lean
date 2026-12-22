import Mlc.Foundations.FDynSectorPullback
import Mlc.Foundations.FDynInverseBranch
import Mlc.Foundations.FDynBottcherUc
import Mlc.Foundations.FDynPacmanCut

/-!
# The side of a point of the dynamical plane, and the orbits that stay on the side of `1/2`

Let `c ∈ M`, `ψ` an inverse Böttcher coordinate, and `H w = -f_c(w)`. `PtSide ψ a b w p`: the point `p` is joined, off the
rays `a, b` and their landing point `w`, to a point of the sector `(a, b)`. For `p = c` this is `SideIn`.

* `PtSide.neg_fc`: if the rays `θ`, `1 - θ` land together, `1/4 < θ`, then `H` maps the side `(θ, 1 - θ)` into the
  side `(2θ - 1/2, 3/2 - 2θ)` of the pair of rays `2θ - 1/2`, `3/2 - 2θ`.
* `PtSide.mono_symm`: the side `(a, 1 - a)` of a landing pair lies in the side `(t, 1 - t)` of a landing pair, `t < a`.
* `image_fc_ptSide`: `f` maps the side `(θ, 1 - θ)`, `1/4 < θ`, bijectively onto the side `(2θ, 2 - 2θ)`.
* Let the rays `1/3`, `2/3` land together at a fixed point `z ≠ 0`; `S` is the side `(1/3, 2/3)` and `U` the side
  `(1/6, 5/6)` of the opposite pair, which lands at `-z`. Then `S ⊆ U` and `H : S → U` is bijective (`image_neg_fc_thirds`,
  `injOn_neg_fc_thirds`).
* `eq_neg_beta_of_ptSide`: if the landing point `β` of the ray `0` is repelling, the only point of `K_c` whose `H`-orbit
  stays in `S` is `-β`. This is `eq_fixed_of_orbit_mem`: `H` expands `S` onto `U ⊇ closure S ∩ K_c`.
-/

open Complex Filter Topology Set Metric
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ} {a b : ℝ} {w p : ℂ}

/-- The point `p` is joined off the rays `a, b` and `w` to a point of the sector `(a, b)`. -/
def PtSide (ψ : ℂ → ℂ) (a b : ℝ) (w p : ℂ) : Prop :=
  ∃ φ s : ℝ, 0 < s ∧ a < φ ∧ φ < b ∧ JoinedOff (rayGraph ψ a b w) p (extRay ψ φ s)

lemma PtSide.not_mem (hp : PtSide ψ a b w p) : p ∉ rayGraph ψ a b w := by
  obtain ⟨φ, s, -, -, -, q, h0, -, hq⟩ := hp
  exact h0 ▸ hq 0

/-- The side is a component of the complement of the rays. -/
lemma IsInvBottcher.setOf_ptSide (h : IsInvBottcher c ψ) (hab : a < b) (hba : b < a + 1)
    (ha : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 w)) (hb : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 w)) :
    {p | PtSide ψ a b w p} = connectedComponentIn (rayGraph ψ a b w)ᶜ (extRay ψ ((a + b) / 2) 1) := by
  have hsec : ∀ φ s : ℝ, 0 < s → a < φ → φ < b →
      JoinedOff (rayGraph ψ a b w) (extRay ψ φ s) (extRay ψ ((a + b) / 2) 1) := fun φ s hs h1 h2 =>
    h.toExt.joinedOff_sector (h.toExt.landing_green ha)
      (fun ξ hξ m => ⟨(not_exists_int_add_eq_of_lt hba hξ).1 m, (not_exists_int_add_eq_of_lt hba hξ).2 m⟩)
      (show φ ∈ Ioo a b from ⟨h1, h2⟩) ⟨by linarith, by linarith⟩ hs one_pos
  have hmid : extRay ψ ((a + b) / 2) 1 ∈ (rayGraph ψ a b w)ᶜ := by
    obtain ⟨q, h0, -, hq⟩ := hsec _ 1 one_pos (by linarith : a < (a + b) / 2) (by linarith)
    exact h0 ▸ hq 0
  ext x
  constructor
  · rintro ⟨φ, s, hs, h1, h2, hJ⟩
    obtain ⟨q, h0, h1', hq⟩ := hJ.trans (hsec φ s hs h1 h2)
    exact (isPreconnected_range q.continuous).subset_connectedComponentIn ⟨1, h1'⟩
      (by rintro _ ⟨t, rfl⟩; exact hq t) ⟨0, h0⟩
  · intro hx
    have hCo : IsOpen (connectedComponentIn (rayGraph ψ a b w)ᶜ (extRay ψ ((a + b) / 2) 1)) :=
      (h.toExt.isClosed_rayGraph ha hb).isOpen_compl.connectedComponentIn
    obtain ⟨γ, hγ⟩ := ((hCo.isConnected_iff_isPathConnected).1
      ⟨⟨x, hx⟩, isPreconnected_connectedComponentIn⟩).joinedIn x hx _ (mem_connectedComponentIn hmid)
    exact ⟨_, 1, one_pos, by linarith, by linarith, γ.toContinuousMap, γ.source, γ.target,
      fun t => connectedComponentIn_subset _ _ (hγ t)⟩

/-- In an open set, the complement of a component is open. -/
lemma isOpen_diff_connectedComponentIn {O : Set ℂ} (hO : IsOpen O) (x : ℂ) :
    IsOpen (O \ connectedComponentIn O x) := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨hv, hvx⟩
  filter_upwards [hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hv)] with u hu
  refine ⟨connectedComponentIn_subset _ _ hu, fun hux => hvx ?_⟩
  rw [connectedComponentIn_eq hux, ← connectedComponentIn_eq hu]
  exact mem_connectedComponentIn hv

/-- The landing point of a ray of the sector is on the side of the sector. -/
lemma IsInvBottcher.ptSide_of_landing (h : IsInvBottcher c ψ) (hba : b < a + 1)
    (ha : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 w)) {φ : ℝ} (h1 : a < φ) (h2 : φ < b)
    (hp : Tendsto (extRay ψ φ) (𝓝[>] 0) (𝓝 p)) (hpw : p ≠ w) : PtSide ψ a b w p := by
  have hpK : p ∈ K c := (green_function_eq_zero_iff_mem_K c p).1 (h.toExt.landing_green hp)
  have hang := not_exists_int_add_eq_of_lt hba (show φ ∈ Ioo a b from ⟨h1, h2⟩)
  refine ⟨φ, 1, one_pos, h1, h2, h.toExt.joinedOff_landing_ray_one hp ?_ ?_⟩
  · rintro (e | ⟨s, hs, e | e⟩)
    · exact hpw e
    · exact h.extRay_not_mem a hs (e ▸ hpK)
    · exact h.extRay_not_mem b hs (e ▸ hpK)
  · rintro τ hτ (e | ⟨s, hs, e | e⟩)
    · have := h.toExt.green_extRay φ hτ
      rw [e, h.toExt.landing_green ha] at this
      exact hτ.ne this
    · exact h.toExt.extRay_ne_of_angle hτ hs (fun m => hang.1 m) e
    · exact h.toExt.extRay_ne_of_angle hτ hs (fun m => hang.2 m) e

/-- `-f` maps the ray `φ` to the ray `2φ - 1/2`. -/
lemma IsInvBottcher.neg_fc_extRay (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (φ : ℝ) {s : ℝ}
    (hs : 0 < s) : -fc c (extRay ψ φ s) = extRay ψ (2 * φ - 1 / 2) (2 * s) := by
  have := h.extRay_add_half hc (2 * φ - 1 / 2) (show 0 < 2 * s by linarith)
  rw [show 2 * φ - 1 / 2 + 1 / 2 = 2 * φ by ring] at this
  rw [fc_extRay h φ hs, this, neg_neg]

lemma fc_eq_fc_iff {x y : ℂ} : fc c x = fc c y ↔ x = y ∨ x = -y := by
  rw [fc_eq, fc_eq, add_left_inj, sq_eq_sq_iff_eq_or_eq_neg]

/-- **`-f` maps the side `(θ, 1 - θ)` into the side `(2θ - 1/2, 3/2 - 2θ)`.** -/
theorem PtSide.neg_fc (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {θ : ℝ} (h14 : 1 / 4 < θ)
    {u w' : ℂ} (hu₁ : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 u))
    (hu₂ : Tendsto (extRay ψ (1 - θ)) (𝓝[>] 0) (𝓝 u))
    (hw' : Tendsto (extRay ψ (2 * θ - 1 / 2)) (𝓝[>] 0) (𝓝 w')) (hp : PtSide ψ θ (1 - θ) u p) :
    PtSide ψ (2 * θ - 1 / 2) (3 / 2 - 2 * θ) w' (-fc c p) := by
  obtain ⟨φ, s, hs, h1, h2, q, hq0, hq1, hq⟩ := hp
  have hfu : fc c u = -w' := by
    have := h.tendsto_extRay_add_half hc hw'
    rw [show 2 * θ - 1 / 2 + 1 / 2 = 2 * θ by ring] at this
    exact tendsto_nhds_unique (h.tendsto_extRay_double hu₁) this
  -- the path avoids the opposite graph
  have hneg := h.path_not_mem_opposite hc (a₁ := θ) (a₂ := 1 - θ) (by linarith) (by linarith) hu₁ hu₂
    (b₁ := θ + 1 / 2) (b₂ := 1 - θ + 1 / 2) (β₁ := θ + 1 / 2) (β₂ := 1 - θ + 1 / 2) rfl rfl
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (h.tendsto_extRay_add_half hc hu₂) hs
    ⟨h1, h2⟩ q hq1 hq
  refine ⟨2 * φ - 1 / 2, 2 * s, by linarith, by linarith, by linarith,
    ⟨fun t => -fc c (q t), ((continuous_fc c).comp q.continuous).neg⟩, ?_, ?_, fun t => ?_⟩
  · show -fc c (q 0) = _
    rw [hq0]
  · show -fc c (q 1) = _
    rw [hq1, h.neg_fc_extRay hc φ hs]
  · show -fc c (q t) ∉ _
    have key : ∀ (ξ s' : ℝ), 0 < s' → -fc c (q t) = extRay ψ (2 * ξ - 1 / 2) s' →
        q t = extRay ψ ξ (s' / 2) ∨ q t = extRay ψ (ξ + 1 / 2) (s' / 2) := by
      intro ξ s' hs' e
      have e' := h.neg_fc_extRay hc ξ (half_pos hs')
      rw [show 2 * (s' / 2) = s' by ring, ← e, neg_inj] at e'
      rw [h.extRay_add_half hc ξ (half_pos hs')]
      exact fc_eq_fc_iff.1 e'.symm
    rintro (e | ⟨s', hs', e | e⟩)
    · have : fc c (q t) = fc c u := by rw [hfu, ← e, neg_neg]
      rcases fc_eq_fc_iff.1 this with e' | e'
      · exact hq t (Or.inl e')
      · exact hneg t (Or.inl e')
    · rcases key θ s' hs' e with e' | e'
      · exact hq t (Or.inr ⟨_, half_pos hs', Or.inl e'⟩)
      · exact hneg t (Or.inr ⟨_, half_pos hs', Or.inl e'⟩)
    · rcases key (1 - θ) s' hs' (by rw [e]; congr 1; ring) with e' | e'
      · exact hq t (Or.inr ⟨_, half_pos hs', Or.inr e'⟩)
      · exact hneg t (Or.inr ⟨_, half_pos hs', Or.inr e'⟩)

/-- **Transfer to a larger sector.** If `a' < a < b < b' < a' + 1`, the side `(a, b)` of a landing pair lies in the side
`(a', b')` of a landing pair. -/
theorem PtSide.mono (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {a' b' : ℝ} {w' : ℂ} (haa : a' < a)
    (hbb : b < b') (hba' : b' < a' + 1) (ha : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 w))
    (hb : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 w)) (hb' : Tendsto (extRay ψ b') (𝓝[>] 0) (𝓝 w'))
    (hp : PtSide ψ a b w p) : PtSide ψ a' b' w' p := by
  obtain ⟨φ, s, hs, h1, h2, q, hq0, hq1, hq⟩ := hp
  have e : extRay ψ a' = extRay ψ (a' + 1) := by
    funext s
    have := extRay_add_int ψ a' 1 s
    push_cast at this
    exact this.symm
  exact ⟨φ, s, hs, by linarith, by linarith, q, hq0, hq1,
    h.path_not_mem_opposite hc (by linarith) (by linarith) ha hb e rfl ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hb' hs ⟨h1, h2⟩ q hq1 hq⟩

/-- **Inner transfer.** A point on the side `(a, 1 - a)` of the rays `a`, `1 - a` is on the side `(t, 1 - t)` of every
landing pair `t`, `1 - t` with `0 < t < a`. -/
theorem PtSide.mono_symm (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) {a t : ℝ} {w w' : ℂ} (ht0 : 0 < t)
    (hta : t < a) (_ha : a < 1 / 2) (ha₁ : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 w))
    (ha₂ : Tendsto (extRay ψ (1 - a)) (𝓝[>] 0) (𝓝 w)) (ht₂ : Tendsto (extRay ψ (1 - t)) (𝓝[>] 0) (𝓝 w'))
    (hp : PtSide ψ a (1 - a) w p) : PtSide ψ t (1 - t) w' p :=
  hp.mono h hc hta (by linarith) (by linarith) ha₁ ha₂ ht₂

/-! ## Elementary properties of the sides -/

lemma PtSide.of_joinedOff {q : ℂ} (hJ : JoinedOff (rayGraph ψ a b w) p q) (hq : PtSide ψ a b w q) :
    PtSide ψ a b w p := by
  obtain ⟨φ, s, hs, h1, h2, h⟩ := hq
  exact ⟨φ, s, hs, h1, h2, hJ.trans h⟩

/-- The side of a pair of rays is open. -/
lemma IsInvBottcher.isOpen_ptSide (h : IsInvBottcher c ψ) (hab : a < b) (hba : b < a + 1)
    (ha : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 w)) (hb : Tendsto (extRay ψ b) (𝓝[>] 0) (𝓝 w)) :
    IsOpen {p | PtSide ψ a b w p} := by
  rw [h.setOf_ptSide hab hba ha hb]
  exact (h.toExt.isClosed_rayGraph ha hb).isOpen_compl.connectedComponentIn

/-- A point of a ray of the sector is on the side of the sector. -/
lemma IsInvBottcher.ptSide_extRay (h : IsInvBottcher c ψ) (hba : b < a + 1)
    (ha : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 w)) {φ s : ℝ} (h1 : a < φ) (h2 : φ < b) (hs : 0 < s) :
    PtSide ψ a b w (extRay ψ φ s) :=
  ⟨φ, s, hs, h1, h2, h.toExt.joinedOff_sector (h.toExt.landing_green ha)
    (fun _ hξ m => ⟨(not_exists_int_add_eq_of_lt hba hξ).1 m, (not_exists_int_add_eq_of_lt hba hξ).2 m⟩)
    ⟨h1, h2⟩ ⟨h1, h2⟩ hs hs⟩

/-- The graph of a landing pair of the sector is on the side of the sector. -/
lemma IsInvBottcher.ptSide_of_mem_rayGraph (h : IsInvBottcher c ψ) (hba : b < a + 1)
    (ha : Tendsto (extRay ψ a) (𝓝[>] 0) (𝓝 w)) {a' b' : ℝ} {w' : ℂ} (ha' : a < a' ∧ a' < b) (hb' : a < b' ∧ b' < b)
    (hw' : Tendsto (extRay ψ a') (𝓝[>] 0) (𝓝 w')) (hne : w' ≠ w) (hp : p ∈ rayGraph ψ a' b' w') :
    PtSide ψ a b w p := by
  rcases hp with rfl | ⟨s, hs, rfl | rfl⟩
  · exact h.ptSide_of_landing hba ha ha'.1 ha'.2 hw' hne
  · exact h.ptSide_extRay hba ha ha'.1 ha'.2 hs
  · exact h.ptSide_extRay hba ha hb'.1 hb'.2 hs

lemma rayGraph_add_int (ψ : ℂ → ℂ) (a b : ℝ) (w : ℂ) (k : ℤ) :
    rayGraph ψ (a + k) (b + k) w = rayGraph ψ a b w := by
  unfold rayGraph
  simp only [extRay_add_int]

lemma PtSide.add_int (hp : PtSide ψ a b w p) (k : ℤ) : PtSide ψ (a + k) (b + k) w p := by
  obtain ⟨φ, s, hs, h1, h2, hJ⟩ := hp
  exact ⟨φ + k, s, hs, by linarith, by linarith, by rwa [rayGraph_add_int, extRay_add_int]⟩

/-- `w ↦ -w` maps the side `(a, b)` into the side `(a + 1/2, b + 1/2)`. -/
lemma PtSide.neg (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (hp : PtSide ψ a b w p) :
    PtSide ψ (a + 1 / 2) (b + 1 / 2) (-w) (-p) := by
  obtain ⟨φ, s, hs, h1, h2, q, hq0, hq1, hq⟩ := hp
  refine ⟨φ + 1 / 2, s, hs, by linarith, by linarith, ⟨fun t => -q t, q.continuous.neg⟩, by simp [hq0], ?_,
    fun t => ?_⟩
  · show -q 1 = _
    rw [hq1, h.extRay_add_half hc φ hs]
  · show -q t ∉ _
    rintro (e | ⟨r, hr, e | e⟩)
    · exact hq t (Or.inl (neg_inj.1 e))
    · exact hq t (Or.inr ⟨r, hr, Or.inl (neg_inj.1 (e.trans (h.extRay_add_half hc a hr)))⟩)
    · exact hq t (Or.inr ⟨r, hr, Or.inr (neg_inj.1 (e.trans (h.extRay_add_half hc b hr)))⟩)

lemma neg_mem_rayGraph (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (hp : p ∈ rayGraph ψ a b w) :
    -p ∈ rayGraph ψ (a + 1 / 2) (b + 1 / 2) (-w) := by
  rcases hp with rfl | ⟨s, hs, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s, hs, Or.inl (h.extRay_add_half hc a hs).symm⟩
  · exact Or.inr ⟨s, hs, Or.inr (h.extRay_add_half hc b hs).symm⟩

/-! ## `f` on the side `(θ, 1 - θ)`, `1/4 < θ` -/

section Double

variable {θ : ℝ} {u : ℂ}

/-- A path from the side `(θ, 1 - θ)` avoids the opposite graph. -/
lemma IsInvBottcher.path_opposite (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (h14 : 1 / 4 < θ)
    (_h12 : θ < 1 / 2) (hu₁ : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 u))
    (hu₂ : Tendsto (extRay ψ (1 - θ)) (𝓝[>] 0) (𝓝 u)) {φ s : ℝ} (hs : 0 < s) (hφ : θ < φ ∧ φ < 1 - θ)
    (q : C(𝕀, ℂ)) (hq1 : q 1 = extRay ψ φ s) (hq : ∀ t, q t ∉ rayGraph ψ θ (1 - θ) u) :
    ∀ t, q t ∉ rayGraph ψ (θ + 1 / 2) (1 - θ + 1 / 2) (-u) :=
  h.path_not_mem_opposite hc (by linarith) (by linarith) hu₁ hu₂ rfl rfl ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ (h.tendsto_extRay_add_half hc hu₂) hs hφ q hq1 hq

/-- The side `(θ, 1 - θ)` is disjoint from its opposite. -/
lemma PtSide.not_neg_of_lt (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (h14 : 1 / 4 < θ) (h12 : θ < 1 / 2)
    (hu₁ : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 u)) (hu₂ : Tendsto (extRay ψ (1 - θ)) (𝓝[>] 0) (𝓝 u))
    (hp : PtSide ψ θ (1 - θ) u p) : ¬ PtSide ψ θ (1 - θ) u (-p) := by
  rintro ⟨φ', s', hs', hφ1', hφ2', hJ'⟩
  obtain ⟨φ, s, hs, hφ1, hφ2, q, hq0, hq1, hq⟩ := hp
  have hop := h.path_opposite hc h14 h12 hu₁ hu₂ hs ⟨hφ1, hφ2⟩ q hq1 hq
  have hJ : JoinedOff (rayGraph ψ θ (1 - θ) u) (-p) (extRay ψ (φ + 1 / 2) s) := by
    refine ⟨⟨fun t => -q t, q.continuous.neg⟩, by simp [hq0], ?_, fun t => ?_⟩
    · show -q 1 = _
      rw [hq1, h.extRay_add_half hc φ hs]
    · show -q t ∉ _
      rintro (e | ⟨r, hr, e | e⟩)
      · exact hop t (Or.inl (by rw [← e, neg_neg]))
      · exact hop t (Or.inr ⟨r, hr, Or.inl (by rw [h.extRay_add_half hc _ hr, ← e, neg_neg])⟩)
      · exact hop t (Or.inr ⟨r, hr, Or.inr (by rw [h.extRay_add_half hc _ hr, ← e, neg_neg])⟩)
  exact h.noPathAvoiding_rayGraph (by linarith) (by linarith) hu₁ hu₂ ⟨hφ1', hφ2'⟩
    (show 1 - θ < φ + 1 / 2 ∧ φ + 1 / 2 < θ + 1 from ⟨by linarith, by linarith⟩) hs' hs
    (hJ'.symm.trans hJ)

/-- `f` is injective on the side `(θ, 1 - θ)`. -/
lemma injOn_fc_ptSide (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (h14 : 1 / 4 < θ) (h12 : θ < 1 / 2)
    (hu₁ : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 u)) (hu₂ : Tendsto (extRay ψ (1 - θ)) (𝓝[>] 0) (𝓝 u)) :
    InjOn (fc c) {p | PtSide ψ θ (1 - θ) u p} := by
  intro x hx y hy e
  rcases fc_eq_fc_iff.1 e with e | e
  · exact e
  · exact (PtSide.not_neg_of_lt h hc h14 h12 hu₁ hu₂ hy (e ▸ hx)).elim

/-- The preimage of the graph of the rays `2θ`, `2 - 2θ` is the graph of `θ`, `1 - θ` with its opposite. -/
lemma mem_or_neg_mem_rayGraph_of_fc (h : IsInvBottcher c ψ) {x : ℂ}
    (hx : fc c x ∈ rayGraph ψ (2 * θ) (2 - 2 * θ) (fc c u)) :
    x ∈ rayGraph ψ θ (1 - θ) u ∨ -x ∈ rayGraph ψ θ (1 - θ) u := by
  have key : ∀ (ξ s' : ℝ), 0 < s' → fc c x = extRay ψ (2 * ξ) s' →
      x = extRay ψ ξ (s' / 2) ∨ -x = extRay ψ ξ (s' / 2) := by
    intro ξ s' hs' e
    have e' := fc_extRay h ξ (half_pos hs')
    rw [show 2 * (s' / 2) = s' by ring, ← e] at e'
    rcases fc_eq_fc_iff.1 e' with e | e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases hx with e | ⟨s', hs', e | e⟩
  · rcases fc_eq_fc_iff.1 e with e | e
    · exact Or.inl (Or.inl e)
    · exact Or.inr (Or.inl (by rw [e, neg_neg]))
  · rcases key θ s' hs' e with e | e
    · exact Or.inl (Or.inr ⟨_, half_pos hs', Or.inl e⟩)
    · exact Or.inr (Or.inr ⟨_, half_pos hs', Or.inl e⟩)
  · rcases key (1 - θ) s' hs' (by rw [e]; congr 1; ring) with e | e
    · exact Or.inl (Or.inr ⟨_, half_pos hs', Or.inr e⟩)
    · exact Or.inr (Or.inr ⟨_, half_pos hs', Or.inr e⟩)

lemma fc_mem_rayGraph (h : IsInvBottcher c ψ) {x : ℂ} (hx : x ∈ rayGraph ψ θ (1 - θ) u) :
    fc c x ∈ rayGraph ψ (2 * θ) (2 - 2 * θ) (fc c u) := by
  rcases hx with rfl | ⟨s, hs, rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨2 * s, by linarith, Or.inl (fc_extRay h _ hs)⟩
  · exact Or.inr ⟨2 * s, by linarith, Or.inr (by rw [fc_extRay h _ hs]; congr 1; ring)⟩

/-- **`f` maps the side `(θ, 1 - θ)`, `1/4 < θ`, onto the side `(2θ, 2 - 2θ)` of the image pair.** -/
theorem image_fc_ptSide (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet) (h14 : 1 / 4 < θ) (h12 : θ < 1 / 2)
    (hu₁ : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 u)) (hu₂ : Tendsto (extRay ψ (1 - θ)) (𝓝[>] 0) (𝓝 u)) :
    fc c '' {p | PtSide ψ θ (1 - θ) u p} = {p | PtSide ψ (2 * θ) (2 - 2 * θ) (fc c u) p} := by
  have hv₁ : Tendsto (extRay ψ (2 * θ)) (𝓝[>] 0) (𝓝 (fc c u)) := h.tendsto_extRay_double hu₁
  have hv₂ : Tendsto (extRay ψ (2 - 2 * θ)) (𝓝[>] 0) (𝓝 (fc c u)) := by
    have := h.tendsto_extRay_double hu₂
    rwa [show 2 * (1 - θ) = 2 - 2 * θ by ring] at this
  have hSeq := h.setOf_ptSide (by linarith) (by linarith) hu₁ hu₂
  have hUeq := h.setOf_ptSide (by linarith) (by linarith) hv₁ hv₂
  have hSo := h.isOpen_ptSide (by linarith) (by linarith) hu₁ hu₂
  set S := {p | PtSide ψ θ (1 - θ) u p} with hS
  set U := {p | PtSide ψ (2 * θ) (2 - 2 * θ) (fc c u) p} with hU
  have hΓ : IsOpen (rayGraph ψ θ (1 - θ) u)ᶜ := (h.toExt.isClosed_rayGraph hu₁ hu₂).isOpen_compl
  have hUc : IsPreconnected U := by rw [hUeq]; exact isPreconnected_connectedComponentIn
  have hsub : fc c '' S ⊆ U := by
    rintro _ ⟨x, ⟨φ, s, hs, h1, h2, q, hq0, hq1, hq⟩, rfl⟩
    have hop := h.path_opposite hc h14 h12 hu₁ hu₂ hs ⟨h1, h2⟩ q hq1 hq
    refine ⟨2 * φ, 2 * s, by linarith, by linarith, by linarith,
      ⟨fun t => fc c (q t), (continuous_fc c).comp q.continuous⟩, ?_, ?_, fun t => ?_⟩
    · show fc c (q 0) = _
      rw [hq0]
    · show fc c (q 1) = _
      rw [hq1, fc_extRay h φ hs]
    · show fc c (q t) ∉ _
      intro ht
      rcases mem_or_neg_mem_rayGraph_of_fc h ht with e | e
      · exact hq t e
      · refine hop t ?_
        rcases e with e | ⟨r, hr, e | e⟩
        · exact Or.inl (by rw [← e, neg_neg])
        · exact Or.inr ⟨r, hr, Or.inl (by rw [h.extRay_add_half hc _ hr, ← e, neg_neg])⟩
        · exact Or.inr ⟨r, hr, Or.inr (by rw [h.extRay_add_half hc _ hr, ← e, neg_neg])⟩
  refine hsub.antisymm ?_
  -- the points off `Γ ∪ S` with their opposites
  have hTo : IsOpen ((rayGraph ψ θ (1 - θ) u)ᶜ \ S) := by
    rw [hSeq]; exact isOpen_diff_connectedComponentIn hΓ _
  set T := (rayGraph ψ θ (1 - θ) u)ᶜ \ S with hT
  have hNo : IsOpen (T ∩ (fun x => -x) ⁻¹' T) := hTo.inter (hTo.preimage continuous_neg)
  have hcov : U ⊆ fc c '' S ∪ fc c '' (T ∩ (fun x => -x) ⁻¹' T) := by
    intro y hy
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y - c) (n := 2) (by norm_num)
    have hry : fc c r = y := by rw [fc_eq, hr]; ring
    have hΓr : ∀ x, fc c x = y → x ∉ rayGraph ψ θ (1 - θ) u := fun x hx hxΓ =>
      PtSide.not_mem hy (hx ▸ fc_mem_rayGraph h hxΓ)
    by_cases h1 : r ∈ S
    · exact Or.inl ⟨r, h1, hry⟩
    by_cases h2 : -r ∈ S
    · exact Or.inl ⟨-r, h2, (fc_neg c r).trans hry⟩
    · exact Or.inr ⟨r, ⟨⟨hΓr r hry, h1⟩, ⟨hΓr (-r) ((fc_neg c r).trans hry), h2⟩⟩, hry⟩
  have hdisj : Disjoint (fc c '' S) (fc c '' (T ∩ (fun x => -x) ⁻¹' T)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, ⟨hy1, hy2⟩, e⟩
    rcases fc_eq_fc_iff.1 e with e | e
    · exact hy1.2 (e ▸ hx)
    · refine hy2.2 ?_
      show -y ∈ S
      rwa [e, neg_neg]
  have hmid : extRay ψ (1 / 2) 1 ∈ S := h.ptSide_extRay (by linarith) hu₁ h12 (by linarith) one_pos
  exact hUc.subset_left_of_subset_union (isOpenMap_fc c _ hSo) (isOpenMap_fc c _ hNo) hdisj hcov
    ⟨_, hsub (mem_image_of_mem _ hmid), mem_image_of_mem _ hmid⟩

end Double

/-! ## The rays `1/3`, `2/3` and the opposite rays -/

section Thirds

variable {z β : ℂ}

/-- A path from the side `(1/3, 2/3)` avoids the opposite graph. -/
lemma IsInvBottcher.path_thirds (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (h₁ : Tendsto (extRay ψ (1 / 3)) (𝓝[>] 0) (𝓝 z)) (h₂ : Tendsto (extRay ψ (2 / 3)) (𝓝[>] 0) (𝓝 z))
    {φ s : ℝ} (hs : 0 < s) (hφ : 1 / 3 < φ ∧ φ < 2 / 3) (q : C(𝕀, ℂ)) (hq1 : q 1 = extRay ψ φ s)
    (hq : ∀ t, q t ∉ rayGraph ψ (1 / 3) (2 / 3) z) : ∀ t, q t ∉ rayGraph ψ (1 / 6) (5 / 6) (-z) := by
  have e : extRay ψ (1 / 6) = extRay ψ (7 / 6) := by
    funext s
    rw [← extRay_add_int ψ (1 / 6) 1 s]; congr 1; norm_num
  have h56 := h.tendsto_extRay_add_half hc h₁
  rw [show (1 / 3 + 1 / 2 : ℝ) = 5 / 6 by norm_num] at h56
  exact h.path_not_mem_opposite hc (by norm_num) (by norm_num) h₁ h₂ e rfl
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h56 hs hφ q hq1 hq

/-- The side `(1/3, 2/3)` lies in the side `(1/6, 5/6)` of the opposite pair. -/
lemma PtSide.sixths (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (h₁ : Tendsto (extRay ψ (1 / 3)) (𝓝[>] 0) (𝓝 z)) (h₂ : Tendsto (extRay ψ (2 / 3)) (𝓝[>] 0) (𝓝 z))
    (hp : PtSide ψ (1 / 3) (2 / 3) z p) : PtSide ψ (1 / 6) (5 / 6) (-z) p := by
  obtain ⟨φ, s, hs, hφ1, hφ2, q, hq0, hq1, hq⟩ := hp
  exact ⟨φ, s, hs, by linarith, by linarith, q, hq0, hq1, h.path_thirds hc h₁ h₂ hs ⟨hφ1, hφ2⟩ q hq1 hq⟩

/-- The side `(1/3, 2/3)` is disjoint from its opposite. -/
lemma PtSide.not_neg (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (h₁ : Tendsto (extRay ψ (1 / 3)) (𝓝[>] 0) (𝓝 z)) (h₂ : Tendsto (extRay ψ (2 / 3)) (𝓝[>] 0) (𝓝 z))
    (hp : PtSide ψ (1 / 3) (2 / 3) z p) : ¬ PtSide ψ (1 / 3) (2 / 3) z (-p) := by
  have e : (1 - 1 / 3 : ℝ) = 2 / 3 := by norm_num
  have := PtSide.not_neg_of_lt h hc (θ := 1 / 3) (p := p) (by norm_num) (by norm_num) h₁ (by rwa [e]) (by rwa [e])
  rwa [e] at this

lemma differentiable_neg_fc (c : ℂ) : Differentiable ℂ fun x : ℂ => -fc c x := by
  unfold fc; fun_prop

lemma deriv_neg_fc (c x : ℂ) : deriv (fun x : ℂ => -fc c x) x = -(2 * x) := by
  have h : HasDerivAt (fun x : ℂ => x ^ 2 + c) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const c
  exact h.neg.deriv

lemma injOn_neg_fc_thirds (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (h₁ : Tendsto (extRay ψ (1 / 3)) (𝓝[>] 0) (𝓝 z)) (h₂ : Tendsto (extRay ψ (2 / 3)) (𝓝[>] 0) (𝓝 z)) :
    InjOn (fun x : ℂ => -fc c x) {p | PtSide ψ (1 / 3) (2 / 3) z p} := by
  intro x hx y hy e
  rcases fc_eq_fc_iff.1 (neg_inj.1 e) with e | e
  · exact e
  · exact (PtSide.not_neg h hc h₁ h₂ hy (e ▸ hx)).elim

/-- **`-f` maps the side `(1/3, 2/3)` onto the side `(1/6, 5/6)` of the opposite pair.** -/
theorem image_neg_fc_thirds (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (h₁ : Tendsto (extRay ψ (1 / 3)) (𝓝[>] 0) (𝓝 z)) (h₂ : Tendsto (extRay ψ (2 / 3)) (𝓝[>] 0) (𝓝 z))
    (hfz : fc c z = z) :
    (fun x : ℂ => -fc c x) '' {p | PtSide ψ (1 / 3) (2 / 3) z p} = {p | PtSide ψ (1 / 6) (5 / 6) (-z) p} := by
  have e : (1 - 1 / 3 : ℝ) = 2 / 3 := by norm_num
  have himg := image_fc_ptSide h hc (θ := 1 / 3) (by norm_num) (by norm_num) h₁ (by rwa [e])
  rw [e, hfz] at himg
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := ((himg ▸ mem_image_of_mem (fc c) hx : fc c x ∈ {p | PtSide ψ _ _ z p}).neg h hc).add_int (-1)
    convert this using 1; norm_num
  · intro hy
    have h1 : PtSide ψ (2 * (1 / 3)) (2 - 2 * (1 / 3)) z (-y) := by
      have := PtSide.neg h hc hy
      rw [neg_neg] at this
      convert this using 1 <;> norm_num
    obtain ⟨x, hx, hxy⟩ : -y ∈ fc c '' {p | PtSide ψ (1 / 3) (2 / 3) z p} := by rw [himg]; exact h1
    exact ⟨x, hx, by simp only [hxy, neg_neg]⟩

/-- **The orbits that stay on the side of `1/2`.** Let the rays `1/3`, `2/3` land at a fixed point `z ≠ 0`, and the ray `0`
at a repelling fixed point `β`. If `y ∈ K_c` and all the iterates of `y` under `-f` are on the side `(1/3, 2/3)`,
then `y = -β`. -/
theorem eq_neg_beta_of_ptSide (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (h₁ : Tendsto (extRay ψ (1 / 3)) (𝓝[>] 0) (𝓝 z)) (h₂ : Tendsto (extRay ψ (2 / 3)) (𝓝[>] 0) (𝓝 z))
    (hfz : fc c z = z) (hz0 : z ≠ 0) (hβ : Tendsto (extRay ψ 0) (𝓝[>] 0) (𝓝 β)) (hfβ : fc c β = β)
    (hrep : 1 < ‖2 * β‖) {y : ℂ} (hyK : y ∈ K c)
    (hy : ∀ k, PtSide ψ (1 / 3) (2 / 3) z ((fun x : ℂ => -fc c x)^[k] y)) : y = -β := by
  have h₂' : Tendsto (extRay ψ (5 / 6)) (𝓝[>] 0) (𝓝 (-z)) := by
    have := h.tendsto_extRay_add_half hc h₁
    rwa [show (1 / 3 + 1 / 2 : ℝ) = 5 / 6 by norm_num] at this
  have h₁' : Tendsto (extRay ψ (1 / 6)) (𝓝[>] 0) (𝓝 (-z)) := by
    have := tendsto_extRay_add_int (-1) (h.tendsto_extRay_add_half hc h₂)
    rwa [show (2 / 3 + 1 / 2 + ((-1 : ℤ) : ℝ) : ℝ) = 1 / 6 by norm_num] at this
  have hSeq := h.setOf_ptSide (by norm_num) (by norm_num) h₁ h₂
  have hUeq := h.setOf_ptSide (by norm_num) (by norm_num) h₁' h₂'
  have himg := image_neg_fc_thirds h hc h₁ h₂ hfz
  have hinj := injOn_neg_fc_thirds h hc h₁ h₂
  have hSU : {p | PtSide ψ (1 / 3) (2 / 3) z p} ⊆ {p | PtSide ψ (1 / 6) (5 / 6) (-z) p} :=
    fun p hp => PtSide.sixths h hc h₁ h₂ hp
  have hΓ : IsOpen (rayGraph ψ (1 / 3) (2 / 3) z)ᶜ := (h.toExt.isClosed_rayGraph h₁ h₂).isOpen_compl
  have hΓ' : IsOpen (rayGraph ψ (1 / 6) (5 / 6) (-z))ᶜ := (h.toExt.isClosed_rayGraph h₁' h₂').isOpen_compl
  set S := {p | PtSide ψ (1 / 3) (2 / 3) z p} with hS
  set U := {p | PtSide ψ (1 / 6) (5 / 6) (-z) p} with hU
  have hSo : IsOpen S := by rw [hSeq]; exact hΓ.connectedComponentIn
  have hUo : IsOpen U := by rw [hUeq]; exact hΓ'.connectedComponentIn
  have hUc : IsPreconnected U := by rw [hUeq]; exact isPreconnected_connectedComponentIn
  -- `-β ∈ S`, `z ∈ U`
  have hβz : -β ≠ z := by
    intro e
    have h1 : fc c z = β := by rw [← e, fc_neg, hfβ]
    have h2 : z = β := hfz.symm.trans h1
    exact hz0 (self_eq_neg.1 (by rw [h2] at e ⊢; exact e.symm))
  have hβS : -β ∈ S := by
    have := h.tendsto_extRay_add_half hc hβ
    rw [show (0 + 1 / 2 : ℝ) = 1 / 2 by norm_num] at this
    exact h.ptSide_of_landing (by norm_num) h₁ (by norm_num) (by norm_num) this hβz
  have hzU : z ∈ U := h.ptSide_of_landing (by norm_num) h₁' (φ := 1 / 3) (by norm_num) (by norm_num) h₁
    fun e => hz0 (self_eq_neg.1 e)
  -- the closure of `S` in `K`
  have hcl : closure S ∩ K c ⊆ U := by
    rintro x ⟨hx, hxK⟩
    by_cases hxΓ : x ∈ rayGraph ψ (1 / 3) (2 / 3) z
    · rcases hxΓ with rfl | ⟨s, hs, e | e⟩
      · exact hzU
      · exact (h.extRay_not_mem _ hs (e ▸ hxK)).elim
      · exact (h.extRay_not_mem _ hs (e ▸ hxK)).elim
    · refine hSU ?_
      by_contra hxS
      have hTo : IsOpen ((rayGraph ψ (1 / 3) (2 / 3) z)ᶜ \ S) := by
        rw [hSeq]; exact isOpen_diff_connectedComponentIn hΓ _
      obtain ⟨v, hv, hvS⟩ := mem_closure_iff.1 hx _ hTo ⟨hxΓ, hxS⟩
      exact hv.2 hvS
  have hKc := filled_julia_set_compact c
  have hyK' : ∀ k, (fun x : ℂ => -fc c x)^[k] y ∈ K c := by
    intro k
    induction k with
    | zero => exact hyK
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← fc_mem_K_iff]
      show fc c (-fc c _) ∈ K c
      rw [fc_neg]
      exact fc_mem_K_iff.2 (fc_mem_K_iff.2 ih)
  refine eq_fixed_of_orbit_mem (g := green_function c) (differentiable_neg_fc c) hSo hUo hUc hSU hinj himg
    ?_ (continuous_green_function c) (green_function_nonneg c) (fun x => ?_)
    (fun B => ⟨_, fun x hx => norm_le_of_green_le c hx⟩) hβS (by rw [fc_neg, hfβ]) ?_ hy
    (hKc.inter_left isClosed_closure) hcl fun k => ⟨subset_closure (hy k), hyK' k⟩
  · intro x hx e
    rw [deriv_neg_fc] at e
    have hx0 : x = 0 := by simpa using e
    subst hx0
    exact PtSide.not_neg h hc h₁ h₂ hx (by rw [neg_zero]; exact hx)
  · rw [green_neg, PuzzleBase.green_fc]
  · rw [deriv_neg_fc]; simpa using hrep

end Thirds

end

end MLC.Quadratic

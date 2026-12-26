import Mlc.Research.RaySystemDepth
import Mlc.Research.RaySystemOut

/-!
# A system of rays over a neighbourhood in the parameter plane

Let `c₀ ∈ M`, and let finitely many periodic rays of `f_{c₀}` land at repelling points, at least two at every point.

* `exists_charPair_off`: the sector of the shortest characteristic pair of a cycle contains no image of the two angles `u`, `u'` that we begin with.
  `exists_charPair` has this only for the ends of the sector. At a primitive cycle these can be other orbits.
* `exists_wake_off`: so a wake with `c₀` whose sector contains no image of `u`, `u'`.
* **`exists_domain_of_raySystem`**: there is an open connected set `𝒲` with `c₀ ∈ 𝒲`, such that for all `c ∈ 𝒲`, inside `M` and outside, `f_c` has
  the system of the rays of the same angles, and the same rays land together as for `c₀`. In `M` the set `𝒲` is bounded by finitely many points, and
  `𝒲 ∖ M` is a union of parameter rays.

`𝒲` is a component of the intersection of the wakes, one for every ray. It is not used, and not proved, that the wakes are nested.

Step R3 of `docs/plans/finitely_renormalizable.md`. By hand: classical.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ : ℂ}

/-! ## The characteristic sector contains no image of the two angles -/

/-- The rays `x`, `y` are, modulo `1` and up to the order, the images `2^n u`, `2^n u'`. -/
def ImagePair (u u' : ℝ) (n : ℕ) (x y : ℝ) : Prop :=
  (∃ k l : ℤ, x = 2 ^ n * u + k ∧ y = 2 ^ n * u' + l) ∨ ∃ k l : ℤ, x = 2 ^ n * u' + k ∧ y = 2 ^ n * u + l

/-- **Characteristic pairs, for all images.** The sector contains no image of `u` and `u'`. -/
theorem exists_charPair_off (hc : c ∈ MandelbrotSet) {p : ℕ} (hp : 1 ≤ p) {u u' : ℝ} {w : ℂ} {m m' : ℤ} (hm : (2 : ℝ) ^ p * u = u + m)
    (hm' : (2 : ℝ) ^ p * u' = u' + m') (hne : ∀ l : ℤ, u' ≠ u + l) (hu : Lands c u w) (hu' : Lands c u' w)
    (h0 : ∀ i, (fc c)^[i] w ≠ 0) (h1 : ∀ i, (fc c)^[i] w ≠ c) :
    ∃ a b v, ShortPair c u u' w a b v ∧ PtSide (psiU c) a b v c ∧ OffSector a b ∧ ∀ x, InOrb u u' x → ¬ (a < x ∧ x < b) := by
  obtain ⟨a, b, v, S, hs, O, hmin⟩ := exists_charPair_min (k := 0) hc hp (by simpa using hm) (by simpa using hm') hne hu hu' h0 h1
  refine ⟨a, b, v, S, hs, O, ?_⟩
  have hab := S.lt
  have hba := S.len
  -- the first short pair
  obtain ⟨x₀, y₀, S₀, I₀⟩ : ∃ x y, ShortPair c u u' w x y w ∧ ImagePair u u' 0 x y := by
    have ou : InOrb u u' u := ⟨0, 0, Or.inl (by simp)⟩
    have ou' : InOrb u u' u' := ⟨0, 0, Or.inr (by simp)⟩
    set l : ℤ := -⌊u' - u⌋ with hl
    have e : u' + l = u + Int.fract (u' - u) := by rw [hl]; unfold Int.fract; push_cast; ring
    have f0 : 0 < Int.fract (u' - u) := lt_of_le_of_ne (Int.fract_nonneg _) fun h => hne ⌊u' - u⌋ (by
      have := Int.fract_add_floor (u' - u); rw [← h] at this; linarith)
    have f1 := Int.fract_lt_one (u' - u)
    rcases lt_trichotomy (Int.fract (u' - u)) (1 / 2) with h | h | h
    · exact ⟨u, u' + l, ⟨by linarith, by linarith, ou, ou'.add_int l, hu, hu'.add_int l, 0, rfl⟩, Or.inl ⟨0, l, by simp, by simp⟩⟩
    · exact absurd (landing_eq_zero_of_half hc hu (by rw [← h, ← e]; exact hu'.add_int l)) (h0 0)
    · exact ⟨u' + l, u + 1, ⟨by linarith, by linarith, ou'.add_int l, by simpa using ou.add_int 1, hu'.add_int l, hu.add_one, 0, rfl⟩,
        Or.inr ⟨l, 1, by simp, by simp⟩⟩
  -- the images are not shorter, from some time on
  have himg : ∀ n : ℕ, ∃ x y, ShortPair c u u' w x y ((fc c)^[n] w) ∧ ImagePair u u' n x y ∧ (b - a ≤ y - x ∨ y - x = 2 ^ n * (y₀ - x₀)) := by
    intro n
    induction n with
    | zero => exact ⟨x₀, y₀, S₀, I₀, Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨x, y, S', hxy, hd⟩ := ih
      rw [Function.iterate_succ_apply']
      rcases S'.step hc h0 h1 with h | ⟨h, h2⟩
      · refine ⟨_, _, h, ?_, ?_⟩
        · rcases hxy with ⟨k, l, e1, e2⟩ | ⟨k, l, e1, e2⟩
          · exact Or.inl ⟨2 * k, 2 * l, by rw [e1]; push_cast; ring, by rw [e2]; push_cast; ring⟩
          · exact Or.inr ⟨2 * k, 2 * l, by rw [e1]; push_cast; ring, by rw [e2]; push_cast; ring⟩
        · rcases hd with hd | hd
          · exact Or.inl (by linarith [S'.lt])
          · exact Or.inr (by rw [pow_succ]; linear_combination 2 * hd)
      · refine ⟨_, _, h, ?_, Or.inl (hmin _ h2)⟩
        rcases hxy with ⟨k, l, e1, e2⟩ | ⟨k, l, e1, e2⟩
        · exact Or.inr ⟨2 * l, 2 * k + 1, by rw [e2]; push_cast; ring, by rw [e1]; push_cast; ring⟩
        · exact Or.inl ⟨2 * l, 2 * k + 1, by rw [e2]; push_cast; ring, by rw [e1]; push_cast; ring⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ x y, ShortPair c u u' w x y ((fc c)^[n] w) ∧ ImagePair u u' n x y ∧ b - a ≤ y - x := by
    have hd := sub_pos.2 S₀.lt
    obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (1 / (y₀ - x₀)) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ hd] at hn₀
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨x, y, S', hxy, h | h⟩ := himg n
    · exact ⟨x, y, S', hxy, h⟩
    · have h3 : (2 : ℝ) ^ n₀ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
      have h4 := mul_le_mul_of_nonneg_right h3 hd.le
      linarith [S'.len]
  -- an end of a long image inside the sector
  have hin : ∀ {t s : ℝ} {z : ℂ}, InOrb u u' t → Lands c t z → Lands c s z → (∃ n : ℤ, b - a ≤ s - t + n ∧ s - t + n < 1 / 2 ∨
      b - a ≤ t - s + n ∧ t - s + n < 1 / 2) → a < t → t < b → False := by
    intro t s z ot lt ls hts h2 h3
    rcases eq_or_ne z v with rfl | hz
    · rcases side_split hc h2 h3 (by linarith) S.land₁ lt S.land₂ (critical_value_mem_K hc) hs with h | h
      · have := hmin _ (ShortPair.critLen_mem ⟨h2, by linarith, S.orb₁, ot, S.land₁, lt, S.mem⟩ h)
        linarith
      · have := hmin _ (ShortPair.critLen_mem ⟨h3, by linarith, ot, S.orb₂, lt, S.land₂, S.mem⟩ h)
        linarith
    · obtain ⟨k, k1, k2⟩ := unlinked_of_lands hc hz.symm S.land₁ S.land₂ lt ls (by linarith) h2 h3
      obtain ⟨n, ⟨n1, n2⟩ | ⟨n1, n2⟩⟩ := hts
      · have e1 : ((n - k : ℤ) : ℝ) < 1 := by push_cast; linarith
        have e2 : ((0 : ℤ) : ℝ) < (n - k : ℤ) := by push_cast; linarith
        have e1' : n - k < 1 := by exact_mod_cast e1
        have e2' : 0 < n - k := by exact_mod_cast e2
        omega
      · have e1 : ((n + k : ℤ) : ℝ) < 1 := by push_cast; linarith
        have e2 : ((0 : ℤ) : ℝ) < (n + k : ℤ) := by push_cast; linarith
        have e1' : n + k < 1 := by exact_mod_cast e1
        have e2' : 0 < n + k := by exact_mod_cast e2
        omega
  -- every image is an image of a late time
  have hpk : ∀ {u : ℝ} {m : ℤ}, (2 : ℝ) ^ p * u = u + m → ∀ k i : ℕ, ∃ n : ℤ, (2 : ℝ) ^ i * u = 2 ^ (i + p * k) * u + n := fun {u m} hm k i => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n - 2 ^ (i + p * k) * m, ?_⟩
      rw [hn, Nat.mul_succ, ← add_assoc, pow_add _ (i + p * k) p, mul_assoc, hm]; push_cast; ring
  rintro x ⟨i, l, e⟩ ⟨h2, h3⟩
  have hle : n₀ ≤ i + p * n₀ := by nlinarith
  obtain ⟨x', y', S', hxy, hd⟩ := hn₀ _ hle
  have hlen := S'.len
  have lu := hu.iterate hc (i + p * n₀)
  have lu' := hu'.iterate hc (i + p * n₀)
  rcases e with e | e
  · obtain ⟨n, hn⟩ := hpk hm n₀ i
    have hx : x = 2 ^ (i + p * n₀) * u + ((n + l : ℤ) : ℝ) := by rw [e, hn]; push_cast; ring
    refine hin ⟨i, l, Or.inl e⟩ (hx ▸ lu.add_int (n + l)) lu' ?_ h2 h3
    rw [hx]
    rcases hxy with ⟨k, k', e1, e2⟩ | ⟨k, k', e1, e2⟩
    · exact ⟨k' - k + (n + l), Or.inl (by push_cast; constructor <;> linarith)⟩
    · exact ⟨k' - k - (n + l), Or.inr (by push_cast; constructor <;> linarith)⟩
  · obtain ⟨n, hn⟩ := hpk hm' n₀ i
    have hx : x = 2 ^ (i + p * n₀) * u' + ((n + l : ℤ) : ℝ) := by rw [e, hn]; push_cast; ring
    refine hin ⟨i, l, Or.inr e⟩ (hx ▸ lu'.add_int (n + l)) lu ?_ h2 h3
    rw [hx]
    rcases hxy with ⟨k, k', e1, e2⟩ | ⟨k, k', e1, e2⟩
    · exact ⟨k' - k - (n + l), Or.inr (by push_cast; constructor <;> linarith)⟩
    · exact ⟨k' - k + (n + l), Or.inl (by push_cast; constructor <;> linarith)⟩

/-- **A wake whose sector contains no image of the two angles.** -/
theorem exists_wake_off (hc : c₀ ∈ MandelbrotSet) {p : ℕ} (hp : 1 ≤ p) {u u' : ℝ} {w : ℂ} {m m' : ℤ} (hm : (2 : ℝ) ^ p * u = u + m)
    (hm' : (2 : ℝ) ^ p * u' = u' + m') (hne : ∀ l : ℤ, u' ≠ u + l) (hu : Lands c₀ u w) (hu' : Lands c₀ u' w)
    (h0 : ∀ i, (fc c₀)^[i] w ≠ 0) (h1 : ∀ i, (fc c₀)^[i] w ≠ c₀) (hrep : 1 < ‖deriv ((fc c₀)^[p]) w‖) :
    ∃ a b y, a < b ∧ b < a + 1 ∧ Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) ∧ c₀ ∈ wake a b y ∧
      ∀ x, InOrb u u' x → ¬ (a < x ∧ x < b) := by
  obtain ⟨a, b, v, S, hs, O, hoff⟩ := exists_charPair_off hc hp hm hm' hne hu hu' h0 h1
  obtain ⟨i, rfl⟩ := S.mem
  have hper : ∀ {x : ℝ}, InOrb u u' x → ∃ n : ℤ, (2 : ℝ) ^ p * (2 ^ 0 * x) = 2 ^ 0 * x + n := by
    rintro x ⟨j, l, rfl | rfl⟩
    · exact ⟨2 ^ j * m + (2 ^ p - 1) * l, by push_cast; linear_combination (2 : ℝ) ^ j * hm⟩
    · exact ⟨2 ^ j * m' + (2 ^ p - 1) * l, by push_cast; linear_combination (2 : ℝ) ^ j * hm'⟩
  have hit : ∀ j, (fc c₀)^[j] ((fc c₀)^[i] w) = (fc c₀)^[j + i] w := fun j => (Function.iterate_add_apply _ _ _ _).symm
  have P : PairAngles a b 0 p := ⟨hp, S.lt, by linarith [S.len], hper S.orb₁, hper S.orb₂, O, fun φ h2 h3 j =>
    sameHalf_of_side hc S.land₁ S.land₂ hs O (fun j => by rw [hit]; exact h0 _) h2 h3 j⟩
  have hfix : (fc c₀)^[p] w = w := iterate_fixed_of_landing hc hm hu
  have hr : 1 < ‖deriv ((fc c₀)^[p]) ((fc c₀)^[i] w)‖ := by
    rw [deriv_iterate_cycle hp hfix (fun h => by rw [h, norm_zero] at hrep; linarith)]
    exact hrep
  have good : ∀ {x : ℝ}, Lands c₀ x ((fc c₀)^[i] w) → GoodRay c₀ x 0 p := fun hx =>
    ⟨_, _, by simpa using hx, hr, hx, fun j _ => by rw [hit]; exact h1 _⟩
  obtain ⟨y, h₁, h₂⟩ := P.land_together
  exact ⟨a, b, y, S.lt, by linarith [S.len], h₁, h₂, P.mem_wake_of_sideIn h₁ h₂ hc (good S.land₁) (good S.land₂)
    (sideIn_iff_ptSide.2 ⟨_, tendsto_extRay_of_dynRay S.land₁, tendsto_extRay_of_dynRay S.land₂, hs⟩), hoff⟩

/-! ## The domain of the parameters -/

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {A : I → ℂ}

/-- **The pattern is constant on a connected set.** If `f_c` has a system of the rays `θ i` for every `c` of a connected set, the same rays land together
for all these `c`. The rays can be preperiodic. -/
theorem RaySystem.pattern_of_isPreconnected [Finite I] {W : Set ℂ} (hW : IsPreconnected W) (hex : ∀ c ∈ W, ∃ E A', RaySystem c σ θ E A') (hcW : c₀ ∈ W)
    {E : I → ℝ → ℂ} (h₀ : RaySystem c₀ σ θ E A) : ∀ c ∈ W, ∃ E A', RaySystem c σ θ E A' ∧ ∀ i j, A' i = A' j ↔ A i = A j := by
  refine PairAngles.forall_of_locally_constant hW
    (S := fun c => ∃ E A', RaySystem c σ θ E A' ∧ ∀ i j, A' i = A' j ↔ A i = A j) (fun x hx => ?_) hcW ⟨E, A, h₀, fun _ _ => Iff.rfl⟩
  obtain ⟨E₁, A₁, H₁⟩ := hex x hx
  filter_upwards [H₁.stable_pattern one_pos 1] with z hz
  obtain ⟨E₂, A₂, H₂, -, -, hp₂⟩ := hz
  constructor
  · rintro ⟨E, A', H, hP⟩
    obtain ⟨rfl, -⟩ := H.unique H₂
    exact ⟨E₁, A₁, H₁, fun i j => (hp₂ i j).symm.trans (hP i j)⟩
  · rintro ⟨E, A', H, hP⟩
    obtain ⟨rfl, -⟩ := H.unique H₁
    exact ⟨E₂, A₂, H₂, fun i j => (hp₂ i j).trans (hP i j)⟩

/-- **The system of rays over a domain of parameters.** Let `c₀ ∈ M`, let the rays `θ i` of `f_{c₀}` be periodic, let them land at the repelling points
`A i ≠ c₀`, and let at least two rays land at every one of these points. Then there are an open connected set `𝒲 ∋ c₀` and a finite set `Y` with:

* `M ∩ cl 𝒲 ⊆ 𝒲 ∪ Y`;
* if a point of a parameter ray is in `𝒲`, the whole parameter ray is in `𝒲`;
* for every `c ∈ 𝒲`, in `M` or not, `f_c` has the system of the rays `θ i`, and the same rays land together as for `c₀`. -/
theorem exists_domain_of_raySystem [Finite I] (hc : c₀ ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c₀ (θ i) (A i)) (hrep : ∀ i, 1 < ‖deriv ((fc c₀)^[p]) (A i)‖) (hcA : ∀ i, A i ≠ c₀)
    (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ l : ℤ, θ j ≠ θ i + l) :
    ∃ (W Y : Set ℂ), IsOpen W ∧ IsPreconnected W ∧ c₀ ∈ W ∧ Y.Finite ∧ closure W ∩ MandelbrotSet ⊆ W ∪ Y ∧
      (∀ y ∈ Y, y ∈ MandelbrotSet ∧ y ∉ W) ∧ (Nonempty I → Y.Nonempty) ∧ (∀ ξ r r' : ℝ, 1 < r → 1 < r' → paraRay ξ r ∈ W → paraRay ξ r' ∈ W) ∧
      ∀ c ∈ W, ∃ E A', RaySystem c σ θ E A' ∧ ∀ i j, A' i = A' j ↔ A i = A j := by
  have h₀ := exists_raySystem hc hθ hl hp hrep
  -- the angles are periodic
  have hpow : ∀ (n : ℕ) i, ∃ k : ℤ, θ (σ^[n] i) = 2 ^ n * θ i + k := fun n i => by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k', hk'⟩ := hθ (σ^[n] i)
      exact ⟨2 * k + k', by rw [Function.iterate_succ_apply', hk', hk]; push_cast; ring⟩
  have hm : ∀ i, ∃ m : ℤ, (2 : ℝ) ^ p * θ i = θ i + m := fun i => by
    obtain ⟨k, hk⟩ := hpow p i
    rw [hper] at hk
    exact ⟨-k, by push_cast; linarith⟩
  have hit : ∀ n i, (fc c₀)^[n] (A i) = A (σ^[n] i) := fun n i => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h₀.fixed, Function.iterate_succ_apply']
  -- a wake for every ray
  have hwake : ∀ i, ∃ a b y, a < b ∧ b < a + 1 ∧ Tendsto (paraRay a) (𝓝[>] 1) (𝓝 y) ∧ Tendsto (paraRay b) (𝓝[>] 1) (𝓝 y) ∧ c₀ ∈ wake a b y ∧
      ∀ (n : ℕ) (l : ℤ), ¬ (a < 2 ^ n * θ i + l ∧ 2 ^ n * θ i + l < b) := fun i => by
    obtain ⟨j, hj, hne⟩ := htwo i
    obtain ⟨m, hm₁⟩ := hm i
    obtain ⟨m', hm₂⟩ := hm j
    obtain ⟨a, b, y, h1, h2, h3, h4, h5, h6⟩ := exists_wake_off hc hp hm₁ hm₂ hne (hl i) (hj ▸ hl j)
      (fun n => by rw [hit]; exact h₀.alpha_ne _) (fun n => by rw [hit]; exact hcA _) (hrep i)
    exact ⟨a, b, y, h1, h2, h3, h4, h5, fun n l => h6 _ ⟨n, l, Or.inl rfl⟩⟩
  choose a b y hab hba h₁ h₂ hcW hoff using hwake
  set V : Set ℂ := ⋂ i, wake (a i) (b i) (y i) with hV
  have hVo : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_wake (h₁ i) (h₂ i)
  have hcV : c₀ ∈ V := mem_iInter.2 hcW
  set W := connectedComponentIn V c₀ with hW
  have hWV : W ⊆ V := connectedComponentIn_subset _ _
  have hcW' : c₀ ∈ W := mem_connectedComponentIn hcV
  have hsec : ∀ c ∈ V, c ∉ MandelbrotSet → ∀ i, c ∈ paraSector (a i) (b i) := fun c hcV hcM i => by
    rw [← wake_diff_M (h₁ i) (h₂ i) (hab i) (hba i)]; exact ⟨mem_iInter.1 hcV i, hcM⟩
  -- the system exists over the intersection of the wakes
  have hex : ∀ c ∈ V, ∃ E A', RaySystem c σ θ E A' := by
    intro c hcV
    by_cases hcM : c ∈ MandelbrotSet
    · have hgood : ∀ i, ∃ z, Lands c (θ i) z ∧ 1 < ‖deriv ((fc c)^[p]) z‖ := fun i => by
        obtain ⟨m, hm₁⟩ := hm i
        have : GoodRay c (θ i) 0 p := by
          by_contra h
          obtain ⟨j, -, hj⟩ := exists_paraRay_of_not_goodRay hcM hp (m := m) (by simpa using hm₁) h
          exact not_mem_wake_of_not_sector (h₁ i) (h₂ i) (hab i) (hba i) (hoff i j) hj (mem_iInter.1 hcV i)
        obtain ⟨z, w, T⟩ := this
        exact ⟨z, by simpa using T.tail, T.rep⟩
      choose A' hA' hr' using hgood
      exact ⟨_, A', exists_raySystem hcM hθ hA' hp hr'⟩
    · rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
      · exact ⟨fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i,
          fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i, fun i => hI.elim i⟩
      obtain ⟨⟨ξ, r⟩, ⟨-, hr⟩, e⟩ := hsec c hcV hcM i₀
      have hr : 1 < r := hr
      refine exists_raySystem_of_exterior hr e hθ fun i k hk => ?_
      obtain ⟨⟨ξ', r'⟩, ⟨hξ', hr'⟩, e'⟩ := hsec c hcV hcM i
      have hr' : 1 < r' := hr'
      obtain ⟨-, n, hn⟩ := (paraRay_eq_iff' hr' hr).1 (e'.trans e.symm)
      refine hoff i 0 (n - k) ?_
      have e2 : (2 : ℝ) ^ 0 * θ i + ((n - k : ℤ) : ℝ) = ξ' := by push_cast; linarith
      rw [e2]; exact hξ'
  have hpat : ∀ c ∈ W, ∃ E A', RaySystem c σ θ E A' ∧ ∀ i j, A' i = A' j ↔ A i = A j :=
    RaySystem.pattern_of_isPreconnected isPreconnected_connectedComponentIn (fun c hc => hex c (hWV hc)) hcW' h₀
  refine ⟨W, range y, hVo.connectedComponentIn, isPreconnected_connectedComponentIn, hcW', finite_range y, ?_, ?_, fun ⟨i⟩ => ⟨_, i, rfl⟩, ?_, hpat⟩
  · rintro x ⟨hx, hxM⟩
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hxV : x ∈ V := mem_iInter.2 fun i => by
      by_contra hxi
      have hWo := isOpen_wake (h₁ i) (h₂ i)
      have hcl : x ∈ closure (wake (a i) (b i) (y i)) := closure_mono (hWV.trans (iInter_subset _ i)) hx
      exact hcon.2 ⟨i, (frontier_wake_inter_mandelbrot (h₁ i) (h₂ i) ⟨⟨hcl, by rwa [hWo.interior_eq]⟩, hxM⟩).symm⟩
    exact frontier_component_disjoint hVo ⟨hx, by rw [hVo.connectedComponentIn.interior_eq]; exact hcon.1⟩ hxV
  · rintro _ ⟨i, rfl⟩
    exact ⟨mem_mandelbrot_of_tendsto (h₁ i), fun h => wake_subset_compl (mem_iInter.1 (hWV h) i) (Or.inl rfl)⟩
  · intro ξ r r' hr hr' hmem
    have hray : IsPreconnected (paraRay ξ '' Ioi 1) := isPreconnected_Ioi.image _
      (continuousOn_paraRay_joint.comp (f := fun s : ℝ => (ξ, s)) (by fun_prop) fun s hs => hs)
    have hsub : paraRay ξ '' Ioi 1 ⊆ V := by
      rintro _ ⟨s, hs, rfl⟩
      have hs : 1 < s := hs
      refine mem_iInter.2 fun i => paraSector_subset_wake (hab i) (hba i) (mem_mandelbrot_of_tendsto (h₁ i)) ?_
      obtain ⟨⟨ξ', t⟩, ⟨hξ', ht⟩, e⟩ := hsec _ (hWV hmem) (paraRay_mem hr) i
      obtain ⟨-, n, hn⟩ := (paraRay_eq_iff' ht hr).1 e
      refine ⟨(ξ', s), ⟨hξ', hs⟩, ?_⟩
      show paraRay ξ' s = paraRay ξ s
      exact (paraRay_eq_iff' hs hs).2 ⟨rfl, n, hn⟩
    have h1 := hray.subset_connectedComponentIn ⟨r, hr, rfl⟩ hsub ⟨r', hr', rfl⟩
    rwa [← connectedComponentIn_eq hmem] at h1

end

end MLC.Quadratic

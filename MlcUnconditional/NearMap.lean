import MlcUnconditional.NearCover

/-!
# The conjugacy of the discs for a near parameter

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on markings near a parameter. No code of Kurik, no result of Jaswal.

* `NearDisc`: the map near the identity together with its replacement `Φ` near the small Julia set.
* `nearψ`: the map of the disc, `χ₁i ∘ ringMap Φ ∘ χ` up to the level `c` and `Θ` above it.
* **`NearDisc.bij`**: it is a bijection of the discs without the small Julia sets, and it conjugates the return maps.
-/

open Set Filter Topology Complex NoWanderingDomains
open scoped Real

namespace MLC.Qc

open MLC.Quadratic MLC.Research

noncomputable section

variable {y₀ y η η₁ : ℂ} {p : ℕ} {F : LevelFrame y₀ p} {G : LevelFrame y p} {χ χi χ₁ χ₁i Θ Φ : ℂ → ℂ} {t a b s e c d : ℝ} {V₁ : Set ℂ}

/-- The preimage of the image of the disc is in it. -/
lemma Tube.pull {y η : ℂ} {F : LevelFrame y p} {χ χi : ℂ → ℂ} {V : Set ℂ} (X : Tube F η χ χi V) {w : ℂ} (hw : fc η w ∈ V) : ∃ z ∈ F.E, χ z = w := by
  -- a preimage of the point under the return map
  have hp := F.pos
  set u := χi (fc η w) with hu
  have hu0 : u ∈ F.D 0 := X.imaps hw
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q ^ 2 = F.g (p - 1) u - y := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have h1 : fc y q = F.g (p - 1) u := by rw [fc_eq, hq]; ring
  have hE : q ∈ F.E := by show fc y q ∈ F.D (p - 1); rw [h1]; exact F.g_map _ (by omega) hu0
  have h2 : (fc y)^[p] q = u := by rw [← F.return_eq, h1, F.iter_g _ (by omega) u hu0]
  have h3 : fc η (χ q) = fc η w := by rw [← X.conj q hE, h2, hu, X.right _ hw]
  rcases fc_eq_iff.1 h3 with h | h
  · exact ⟨q, hE, h⟩
  · refine ⟨-q, by show fc y (-q) ∈ F.D (p - 1); rw [fc_neg]; exact hE, ?_⟩
    rw [X.neg hE, h, neg_neg]

/-- **The data near a parameter.** -/
structure NearDisc (F : LevelFrame y₀ p) (G : LevelFrame y p) (η η₁ : ℂ) (χ χi χ₁ χ₁i Θ Φ : ℂ → ℂ) (V₁ : Set ℂ) (t a b s e c : ℝ) : Prop where
  N : NearBase F η χ a b s e y G Θ
  X : Tube F η χ χi {w | green_function η w < t}
  X₁ : Tube G η₁ χ₁ χ₁i V₁
  hK₁ : K η₁ ⊆ V₁
  hb : 0 < b
  hab : a < 2 * b
  hat : a < t
  hbc : b < c
  hca : c < a
  P : PlaneCover Φ
  two : ∀ v : ℂ, 0 ≤ v.im → 2 * v.im ≤ c → Φ (2 * v) = 2 * Φ v
  eq : ∀ v : ℂ, b / 2 ≤ v.im → v.im ≤ c → pt η₁ (Φ v) = χ₁ (Θ (χi (pt η v)))
  away : ∀ z, Θ z ∈ lowD F η χ a → z ∈ lowD F η χ a

/-- **The map of the disc.** -/
def nearψ (η η₁ : ℂ) (χ χ₁i Θ Φ : ℂ → ℂ) (c : ℝ) (z : ℂ) : ℂ := if green_function η (χ z) ≤ c then χ₁i (ringMap η η₁ Φ (χ z)) else Θ z

namespace NearDisc

variable (H : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c)

include H

lemma hba : b < a := H.hbc.trans H.hca

/-- The logarithmic coordinate of a point of the disc. -/
lemma coord {z : ℂ} (hz : z ∈ F.D 0) (hK : χ z ∉ K η) : ∃ v : ℂ, 0 < v.im ∧ pt η v = χ z ∧ green_function η (χ z) = v.im ∧ z = χi (pt η v) := by
  obtain ⟨v, hv, e⟩ := exists_pt H.X.mem hK
  exact ⟨v, hv, e, by rw [← e, green_pt H.X.mem hv], by rw [e, H.X.left z hz]⟩

/-- Above the level `b / 2` the map is `Θ`. -/
lemma eq_Θ {z : ℂ} (hz : z ∈ F.D 0) (h : b / 2 ≤ green_function η (χ z)) (h' : green_function η (χ z) < a) : nearψ η η₁ χ χ₁i Θ Φ c z = Θ z := by
  by_cases hc : green_function η (χ z) ≤ c
  · have hK : χ z ∉ K η := fun e => by rw [(green_function_eq_zero_iff_mem_K η _).2 e] at h; linarith [H.hb]
    obtain ⟨v, hv, e1, e2, e3⟩ := H.coord hz hK
    rw [nearψ, ite_eq_left hc, ← e1, ringMap_pt H.X.mem H.P.ringCover hv, H.eq v (by rw [← e2]; exact h) (by rw [← e2]; exact hc), ← e3]
    exact H.X₁.left _ (H.N.off H.X H.X₁ H.hK₁ H.hb H.hba H.hab H.hat hz h h').1
  · rw [nearψ, ite_eq_right hc]

/-- The images of the points up to the level `c` are in the image of the disc. -/
lemma mem_V {v : ℂ} (hv : 0 < v.im) (hc : v.im ≤ c) : pt η₁ (Φ v) ∈ V₁ := by
  have key : ∀ n : ℕ, ∀ v : ℂ, 0 < v.im → v.im ≤ c → b / 2 ≤ 2 ^ n * v.im → pt η₁ (Φ v) ∈ V₁ := fun n => by
    induction n with
    | zero =>
      intro v hv hc h
      rw [pow_zero, one_mul] at h
      have g0 : green_function η (pt η v) = v.im := green_pt H.X.mem hv
      have g1 : pt η v ∈ {w | green_function η w < t} := by show green_function η _ < t; rw [g0]; linarith [H.hca, H.hat]
      rw [H.eq v h hc]
      exact H.X₁.maps (H.N.off H.X H.X₁ H.hK₁ H.hb H.hba H.hab H.hat (H.X.imaps g1) (by rw [H.X.right _ g1, g0]; exact h) (by rw [H.X.right _ g1, g0]; linarith [H.hca])).1
    | succ n ih =>
      intro v hv hc h
      by_cases h2 : 2 * v.im ≤ c
      · have h3 := ih (2 * v) (by rw [im_two_mul]; positivity) (by rw [im_two_mul]; exact h2) (by rw [im_two_mul]; rw [pow_succ] at h; linarith)
        rw [H.two v hv.le h2, ← fc_pt H.X₁.mem (H.P.pos hv)] at h3
        obtain ⟨z, hz, e⟩ := H.X₁.pull h3
        rw [← e]; exact H.X₁.maps (G.E_sub hz)
      · exact ih v hv hc (by have := one_le_pow₀ (n := n) one_le_two (M₀ := ℝ); nlinarith [H.hbc])
  obtain ⟨n, hn⟩ := exists_scale (b := b) hv
  exact key n v hv hc hn

/-- The value up to the level `c`. -/
lemma low {z : ℂ} (hz : z ∈ F.D 0) {v : ℂ} (hv : 0 < v.im) (e : pt η v = χ z) (hc : v.im ≤ c) : nearψ η η₁ χ χ₁i Θ Φ c z = χ₁i (pt η₁ (Φ v)) ∧ nearψ η η₁ χ χ₁i Θ Φ c z ∈ G.D 0 ∧ χ₁ (nearψ η η₁ χ χ₁i Θ Φ c z) = pt η₁ (Φ v) := by
  have h1 : nearψ η η₁ χ χ₁i Θ Φ c z = χ₁i (pt η₁ (Φ v)) := by
    rw [nearψ, ite_eq_left (by rw [← e, green_pt H.X.mem hv]; exact hc), ← e, ringMap_pt H.X.mem H.P.ringCover hv]
  have h2 := H.mem_V hv hc
  exact ⟨h1, by rw [h1]; exact H.X₁.imaps h2, by rw [h1, H.X₁.right _ h2]⟩

/-- The map takes the disc without the small Julia set into the other one. -/
lemma maps {z : ℂ} (hz : z ∈ lowD F η χ a) (hK : χ z ∉ K η) : nearψ η η₁ χ χ₁i Θ Φ c z ∈ G.D 0 ∧ χ₁ (nearψ η η₁ χ χ₁i Θ Φ c z) ∉ K η₁ := by
  obtain ⟨v, hv, e1, e2, -⟩ := H.coord hz.1 hK
  by_cases hc : v.im ≤ c
  · obtain ⟨-, h1, h2⟩ := H.low hz.1 hv e1 hc
    exact ⟨h1, by rw [h2]; exact pt_notMem H.X₁.mem (H.P.pos hv)⟩
  · rw [H.eq_Θ hz.1 (by rw [e2]; linarith [H.hbc, H.hb]) hz.2]
    exact H.N.off H.X H.X₁ H.hK₁ H.hb H.hba H.hab H.hat hz.1 (by rw [e2]; linarith [H.hbc, H.hb]) hz.2

lemma ret {z : ℂ} (hz : z ∈ F.E) : green_function η (χ ((fc y₀)^[p] z)) = 2 * green_function η (χ z) := by rw [H.X.conj z hz, green_function_functional_eq]

lemma mem_E {z : ℂ} (hz : z ∈ F.D 0) (h : 2 * green_function η (χ z) < a) : z ∈ F.E := H.X.mem_E z hz (by show green_function η _ < t; rw [green_function_functional_eq]; linarith [H.hat])

/-- **The conjugacy** of the return maps. -/
lemma conj {z : ℂ} (hz : z ∈ F.E) (h : 2 * green_function η (χ z) < a) (hK : χ z ∉ K η) :
    nearψ η η₁ χ χ₁i Θ Φ c z ∈ G.E ∧ (fc y)^[p] (nearψ η η₁ χ χ₁i Θ Φ c z) = nearψ η η₁ χ χ₁i Θ Φ c ((fc y₀)^[p] z) := by
  obtain ⟨v, hv, e1, e2, -⟩ := H.coord (F.E_sub hz) hK
  by_cases hc : 2 * v.im ≤ c
  · obtain ⟨-, h1, h2⟩ := H.low (F.E_sub hz) hv e1 (by linarith)
    have hv2 : 0 < (2 * v).im := by rw [im_two_mul]; positivity
    obtain ⟨g1, g2, g3⟩ := H.low (F.return_E hz) hv2 (by rw [← fc_pt H.X.mem hv, e1, H.X.conj z hz]) (by rw [im_two_mul]; exact hc)
    have h3 : fc η₁ (χ₁ (nearψ η η₁ χ χ₁i Θ Φ c z)) = pt η₁ (Φ (2 * v)) := by rw [h2, fc_pt H.X₁.mem (H.P.pos hv), H.two v hv.le hc]
    have hE : nearψ η η₁ χ χ₁i Θ Φ c z ∈ G.E := H.X₁.mem_E _ h1 (by rw [h3, ← g3]; exact H.X₁.maps g2)
    refine ⟨hE, ?_⟩
    rw [← H.X₁.left _ (G.return_E hE), H.X₁.conj _ hE, h3, g1]
  · have hb := H.hb
    have hbc := H.hbc
    obtain ⟨g1, g2⟩ := H.N.conj z hz (by rw [e2]; linarith) h
    have e3 := H.ret hz
    rw [H.eq_Θ (F.E_sub hz) (by rw [e2]; linarith) (by linarith), H.eq_Θ (F.return_E hz) (by rw [e3, e2]; linarith) (by rw [e3]; exact h)]
    refine ⟨g1, ?_⟩
    rw [g2, H.N.id_near _ (F.return_E hz) (by rw [e3]; exact h) (by rw [e3, e2]; linarith)]

/-- The map is odd on the pull back. -/
lemma odd {z : ℂ} (hz : z ∈ F.E) (h : 2 * green_function η (χ z) < a) (hK : χ z ∉ K η) : nearψ η η₁ χ χ₁i Θ Φ c (-z) = -nearψ η η₁ χ χ₁i Θ Φ c z := by
  obtain ⟨v, hv, e1, e2, -⟩ := H.coord (F.E_sub hz) hK
  have hzn : -z ∈ F.E := by show fc y₀ (-z) ∈ F.D (p - 1); rw [fc_neg]; exact hz
  have h0 : z ≠ 0 := fun e => hK (by rw [e, H.X.zero]; exact zero_mem_K H.X.mem)
  have eg : green_function η (χ (-z)) = green_function η (χ z) := by
    have h1 := H.ret hz
    have h2 := H.ret hzn
    rw [← F.return_eq, fc_neg, F.return_eq, h1] at h2; linarith
  have hKn : χ (-z) ∉ K η := by rw [H.X.neg hz, neg_mem_K_iff]; exact hK
  by_cases hc : 2 * v.im ≤ c
  · -- by the covering
    have hvc : v.im ≤ c := by linarith
    have e3 : pt η (v + π) = χ (-z) := by rw [pt_neg H.X.mem hv, e1, H.X.neg hz]
    have hv' : (v + π).im = v.im := by simp
    obtain ⟨g1, -, g3⟩ := H.low (F.E_sub hz) hv e1 hvc
    obtain ⟨g1', -, -⟩ := H.low (F.E_sub hzn) (by rw [hv']; exact hv) e3 (by rw [hv']; exact hvc)
    have h3 : Φ (v + π) = Φ v + π := by
      have h4 := H.two (v + π) (by rw [hv']; exact hv.le) (by rw [hv']; exact hc)
      rw [show 2 * (v + (π : ℂ)) = 2 * v + 2 * π by ring, H.P.period, H.two v hv.le hc] at h4
      linear_combination -(1 / 2 : ℂ) * h4
    have hE := (H.conj hz h hK).1
    have g4 : fc η₁ (pt η₁ (Φ v)) ∈ V₁ := by rw [← g3, ← H.X₁.conj _ hE]; exact H.X₁.maps (G.return_E hE)
    rw [g1', h3, pt_neg H.X₁.mem (H.P.pos hv), H.X₁.ineg (H.mem_V hv hvc) g4, g1]
  · -- by the return map
    have hb := H.hb
    have hbc := H.hbc
    have g1 := H.N.conj z hz (by rw [e2]; linarith) h
    have g2 := H.N.conj (-z) hzn (by rw [eg, e2]; linarith) (by rw [eg]; exact h)
    have e4 : (fc y₀)^[p] (-z) = (fc y₀)^[p] z := by rw [← F.return_eq, fc_neg, F.return_eq]
    rw [H.eq_Θ (F.E_sub hz) (by rw [e2]; linarith) (by linarith [green_function_nonneg η (χ z)]), H.eq_Θ (F.E_sub hzn) (by rw [eg, e2]; linarith) (by rw [eg]; linarith [green_function_nonneg η (χ z)])]
    have h3 : fc y (Θ (-z)) = fc y (Θ z) := by
      have hp := F.pos
      rw [← G.g_iter (p - 1) (by omega) _ (show fc y (Θ (-z)) ∈ G.D (p - 1) from g2.1), ← G.g_iter (p - 1) (by omega) _ (show fc y (Θ z) ∈ G.D (p - 1) from g1.1), G.return_eq, G.return_eq, g1.2, g2.2, e4]
    rcases fc_eq_iff.1 h3 with h4 | h4
    · exact absurd (neg_eq_self.1 (H.N.diffeo.homeo.injective h4)) h0
    · exact h4

/-- Covering maps are injective up to the period. -/
lemma cover_inj {v v' : ℂ} (hv : 0 < v.im) (hv' : 0 < v'.im) (h : pt η₁ (Φ v) = pt η₁ (Φ v')) : pt η v = pt η v' := by
  obtain ⟨n, hn⟩ := (pt_eq_iff H.X₁.mem (H.P.pos hv) (H.P.pos hv')).1 h
  have h1 := add_int_two_pi H.P.period n v'
  have h2 : v = v' + n * (2 * π) := H.P.homeo.injective (hn.trans h1.symm)
  exact (pt_eq_iff H.X.mem hv hv').2 ⟨n, h2⟩

lemma inj_low {z z' : ℂ} (hz : z ∈ F.D 0) (hK : χ z ∉ K η) (hz' : z' ∈ F.D 0) (hK' : χ z' ∉ K η) (h1 : green_function η (χ z) ≤ c) (h2 : green_function η (χ z') ≤ c) (h : nearψ η η₁ χ χ₁i Θ Φ c z = nearψ η η₁ χ χ₁i Θ Φ c z') : z = z' := by
  obtain ⟨v, hv, e1, e2, -⟩ := H.coord hz hK
  obtain ⟨v', hv', e1', e2', -⟩ := H.coord hz' hK'
  have g1 := (H.low hz hv e1 (by rw [← e2]; exact h1)).2.2
  have g2 := (H.low hz' hv' e1' (by rw [← e2']; exact h2)).2.2
  have g3 : pt η₁ (Φ v) = pt η₁ (Φ v') := g1.symm.trans ((congrArg χ₁ h).trans g2)
  have g4 := H.cover_inj hv hv' g3
  have g5 : χ z = χ z' := by rw [← e1, ← e1', g4]
  rw [← H.X.left z hz, g5, H.X.left z' hz']

/-- **The map is injective.** -/
lemma inj {z z' : ℂ} (hz : z ∈ lowD F η χ a) (hK : χ z ∉ K η) (hz' : z' ∈ lowD F η χ a) (hK' : χ z' ∉ K η) (h : nearψ η η₁ χ χ₁i Θ Φ c z = nearψ η η₁ χ χ₁i Θ Φ c z') : z = z' := by
  have hb := H.hb
  have hbc := H.hbc
  -- one above and one below the level `c`
  have mixed : ∀ {z z' : ℂ}, z ∈ lowD F η χ a → z' ∈ lowD F η χ a → χ z' ∉ K η → c < green_function η (χ z) → green_function η (χ z') ≤ c → nearψ η η₁ χ χ₁i Θ Φ c z = nearψ η η₁ χ χ₁i Θ Φ c z' → False := fun {z z'} hz hz' hK' h1 h2 h => by
    rw [H.eq_Θ hz.1 (by linarith) hz.2] at h
    by_cases h3 : b / 2 ≤ green_function η (χ z')
    · rw [H.eq_Θ hz'.1 h3 hz'.2] at h
      have := H.N.diffeo.homeo.injective h
      rw [this] at h1; linarith
    · have h4 : 2 * green_function η (χ z') < a := by linarith [H.hba]
      have h5 := (H.N.E_low _ (H.conj (H.mem_E hz'.1 h4) h4 hK').1).2
      rw [← h, H.N.id_near z hz.1 hz.2 (by linarith)] at h5
      linarith
  by_cases h1 : green_function η (χ z) ≤ c <;> by_cases h2 : green_function η (χ z') ≤ c
  · exact H.inj_low hz.1 hK hz'.1 hK' h1 h2 h
  · exact (mixed hz' hz hK (not_le.1 h2) h1 h.symm).elim
  · exact (mixed hz hz' hK' (not_le.1 h1) h2 h).elim
  · rw [H.eq_Θ hz.1 (by linarith [not_le.1 h1]) hz.2, H.eq_Θ hz'.1 (by linarith [not_le.1 h2]) hz'.2] at h
    exact H.N.diffeo.homeo.injective h

/-- **The map is onto.** -/
lemma surj {u : ℂ} (hu : u ∈ G.D 0) (hK : χ₁ u ∉ K η₁) : ∃ z ∈ lowD F η χ a, χ z ∉ K η ∧ nearψ η η₁ χ χ₁i Θ Φ c z = u := by
  have hb := H.hb
  have hba := H.hba
  have hp := F.pos
  have hcore : IsCompact {z ∈ F.D 0 | green_function η (χ z) ≤ b / 2} := H.X.compact_level (by linarith [H.hat])
  have hsub : ∀ z ∈ {z ∈ F.D 0 | green_function η (χ z) ≤ b / 2}, Θ z ∈ G.E := fun z hz => H.N.core z hz.1 (by linarith [hz.2])
  obtain ⟨M, hM⟩ := hcore.exists_bound_of_continuousOn (f := fun z => green_function η₁ (χ₁ (Θ z))) ((continuous_green_function η₁).comp_continuousOn (H.X₁.cont.comp H.N.diffeo.homeo.continuous.continuousOn fun z hz => G.E_sub (hsub z hz)))
  have key : ∀ n : ℕ, ∀ u ∈ G.D 0, χ₁ u ∉ K η₁ → M < 2 ^ n * green_function η₁ (χ₁ u) → ∃ z ∈ lowD F η χ a, χ z ∉ K η ∧ nearψ η η₁ χ χ₁i Θ Φ c z = u := fun n => by
    induction n with
    | zero =>
      intro u hu hK h
      obtain ⟨z, rfl⟩ := H.N.diffeo.homeo.surjective u
      have hz := H.away z (by rw [← H.N.D_zero]; exact hu)
      have h1 : b / 2 < green_function η (χ z) := by
        by_contra hno
        have h2 := (le_abs_self _).trans (hM z ⟨hz.1, not_lt.1 hno⟩)
        rw [pow_zero, one_mul] at h; linarith
      exact ⟨z, hz, fun e => by rw [(green_function_eq_zero_iff_mem_K η _).2 e] at h1; linarith, H.eq_Θ hz.1 h1.le hz.2⟩
    | succ n ih =>
      intro u hu hK h
      obtain ⟨z, rfl⟩ := H.N.diffeo.homeo.surjective u
      have hz := H.away z (by rw [← H.N.D_zero]; exact hu)
      by_cases h1 : b / 2 ≤ green_function η (χ z)
      · exact ⟨z, hz, fun e => by rw [(green_function_eq_zero_iff_mem_K η _).2 e] at h1; linarith, H.eq_Θ hz.1 h1 hz.2⟩
      -- one step of the return map
      have hE := hsub z ⟨hz.1, (not_le.1 h1).le⟩
      have g1 : green_function η₁ (χ₁ ((fc y)^[p] (Θ z))) = 2 * green_function η₁ (χ₁ (Θ z)) := by rw [H.X₁.conj _ hE, green_function_functional_eq]
      obtain ⟨w, hw, hwK, e⟩ := ih _ (G.return_E hE) (by rw [H.X₁.conj _ hE, fc_mem_K_iff]; exact hK) (by rw [g1]; rw [pow_succ] at h; linarith)
      obtain ⟨q, hq⟩ : ∃ q : ℂ, q ^ 2 = χ w - η := IsAlgClosed.exists_pow_nat_eq _ two_pos
      have h2 : fc η q = χ w := by rw [fc_eq, hq]; ring
      obtain ⟨x, hx, ex⟩ := H.X.pull (w := q) (by rw [h2]; exact H.X.maps hw.1)
      have h3 : (fc y₀)^[p] x = w := by rw [← H.X.left _ (F.return_E hx), H.X.conj x hx, ex, h2, H.X.left w hw.1]
      have h4 : 2 * green_function η (χ x) < a := by rw [← H.ret hx, h3]; exact hw.2
      have h5 : χ x ∉ K η := by rw [ex, ← fc_mem_K_iff, h2]; exact hwK
      obtain ⟨h6, h7⟩ := H.conj hx h4 h5
      rw [h3, e] at h7
      have h8 : fc y (nearψ η η₁ χ χ₁i Θ Φ c x) = fc y (Θ z) := by
        rw [← G.g_iter (p - 1) (by omega) _ (show fc y (nearψ η η₁ χ χ₁i Θ Φ c x) ∈ G.D (p - 1) from h6), ← G.g_iter (p - 1) (by omega) _ (show fc y (Θ z) ∈ G.D (p - 1) from hE), G.return_eq, G.return_eq, h7]
      have h9 := green_function_nonneg η (χ x)
      rcases fc_eq_iff.1 h8 with g2 | g2
      · exact ⟨x, ⟨F.E_sub hx, by linarith⟩, h5, g2⟩
      · have hxn : -x ∈ F.E := by show fc y₀ (-x) ∈ F.D (p - 1); rw [fc_neg]; exact hx
        have g3 : χ (-x) = -χ x := H.X.neg hx
        refine ⟨-x, ⟨F.E_sub hxn, ?_⟩, by rw [g3, neg_mem_K_iff]; exact h5, by rw [H.odd hx h4 h5, g2, neg_neg]⟩
        have g4 := H.ret hxn
        rw [← F.return_eq, fc_neg, F.return_eq, H.ret hx] at g4
        linarith
  have hpos : 0 < green_function η₁ (χ₁ u) := (green_function_pos_iff_not_mem_K η₁ _).2 hK
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / green_function η₁ (χ₁ u)) one_lt_two
  rw [div_lt_iff₀ hpos] at hn
  exact key n u hu hK hn

end NearDisc

end

end MLC.Qc

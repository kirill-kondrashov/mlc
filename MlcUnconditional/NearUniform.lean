import MlcUnconditional.NearHeights

/-! Section 13. A single bound on the markings near a base parameter. -/

open Set Filter Topology Complex NoWanderingDomains

namespace MLC.Qc
open MLC.Quadratic MLC.Research

variable {y₀ y η η₁ : ℂ} {p : ℕ} {F : LevelFrame y₀ p} {G : LevelFrame y p}
  {χ χi χ₁ χ₁i Θ Φ : ℂ → ℂ} {t a b s e c : ℝ} {V₁ : Set ℂ}

/-- The far conjugacy excludes the entire target frame from the far zone. -/
lemma NearDisc.target_low (H : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c)
    (hy₀ : y₀ ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hs : 0 < s)
    (hD : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s) :
    ∀ j < p, ∀ z ∈ G.D j, green_function y z < s := by
  intro j hj z hz
  by_contra! h
  have hk : z ∉ K y := fun h' => by
    rw [(green_function_eq_zero_iff_mem_K y _).2 h'] at h
    exact hs.not_ge h
  have hfar : s ≤ green_function y₀ (bconj y y₀ z) := by rwa [green_bconj hy hy₀ hk]
  have hm : Θ (bconj y y₀ z) ∈ G.D j := by
    rwa [H.N.far _ hfar, bconj_bconj hy hy₀ hk, bconj_self hy hk]
  have hp : bconj y y₀ z ∈ F.part (lowD F η χ a) j := H.Θ_off hj hm
  exact (hD j hj _ hp.1).not_ge hfar

/-- Uniform in the nearby parameter and in the choice of its straightening.
The source disc and all its pullbacks are fixed before the parameter varies. -/
theorem exists_uniform_near_mark {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hy₀ : y₀ ∈ MandelbrotSet)
    (X : Tube F η χ χi {w | green_function η w < t})
    {s' : ℝ} (hb : 0 < b) (hba : b < a) (hab : a < 2 * b) (hat : a < t)
    (hs' : 0 < s') (hss : s' < s)
    (hD : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s')
    {H₀ : ℂ → ℂ} {Q₀ : ℝ} (q₀ : IsQCGeometric H₀ Q₀) (e₀ : ∀ z ∈ F.D 0, χ z = H₀ z) :
    ∃ C > 0, ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ᶠ y in 𝓝 y₀, y ∈ MandelbrotSet →
      ∃ G : LevelFrame y p, G.D 0 = lowD F η χ a ∧
        ∀ {η₁ : ℂ} {χ₁ χ₁i H₁ : ℂ → ℂ} {V₁ : Set ℂ} {Q₁ : ℝ},
        Tube G η₁ χ₁ χ₁i V₁ → K η₁ ⊆ V₁ → IsQCGeometric H₁ Q₁ →
        (∀ z ∈ G.D 0, χ₁ z = H₁ z) →
        ∃ T Th S : ℂ → ℂ,
          Mark (lowFrame X (hb.trans hba)) G {z ∈ lowD F η χ a | χ z ∈ K η}
            {z ∈ G.D 0 | χ₁ z ∈ K η₁} {z | s ≤ green_function y₀ z} T Th S ∧
          (∀ z, s ≤ green_function y₀ z → T z = bconj y₀ y z) ∧
          (∀ j < p, ∀ z ∈ G.D j, green_function y z < s) ∧
          ((∀ z ∈ F.D 0, QcAt k χ z) → (∀ z ∈ G.D 0, QcAt k χ₁ z) →
            ∀ r : ℝ, 0 < r → 3 * r ≤ b →
            let D := {z ∈ lowD F η χ r | χ z ∉ K η}
            {u ∈ lowD G η₁ χ₁ (r / C) | χ₁ u ∉ K η₁} ⊆ T '' D ∧
            T '' D ⊆ {u ∈ lowD G η₁ χ₁ (C * r) | χ₁ u ∉ K η₁}) ∧
          ∀ z ∉ (lowFrame X (hb.trans hba)).all {z ∈ lowD F η χ a | χ z ∈ K η}, QcAt κ T z := by
  have h0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have h1 : (1 : ℝ) / 3 < 1 := by norm_num
  obtain ⟨k0,k1⟩ := transBound_mem h0 h1
  obtain ⟨C,hC,sizes⟩ := exists_near_sizes hk0 hk1
  refine ⟨C,hC,max (1 / 3) (transBound (transBound (1 / 3))), le_max_of_le_left h0,
    max_lt h1 (transBound_mem k0 k1).2, ?_⟩
  obtain ⟨e,he,m,d,small⟩ := exists_near_margins X hb hba hat
  obtain ⟨c,hbc,hca⟩ := exists_between hba
  filter_upwards [small, exists_near_base hy₀ F X hb hba hab hat hs' hss hD he] with y h hbase
  intro hy
  obtain ⟨G,Θ,N⟩ := hbase hy
  refine ⟨G,N.D_zero,?_⟩
  intro η₁ χ₁ χ₁i H₁ V₁ Q₁ X₁ hK₁ q₁ e₁
  obtain ⟨Φ,P,hΦ,two,eq⟩ := exists_near_cover_qc N X X₁ hK₁ hb hab hat hbc hca q₀ q₁ e₀ e₁
  have H : NearDisc F G η η₁ χ χi χ₁ χ₁i Θ Φ V₁ t a b s e c :=
    ⟨N,X,X₁,hK₁,hb,hab,hat,hbc,hca,P,two,eq,h.2 N⟩
  have cG : Cell (G.D 0) := by rw [N.D_zero, ← H.D0]; exact H.cell₀
  have hDs : ∀ j < p, ∀ z ∈ F.D j, green_function y₀ z < s :=
    fun j hj z hz => (hD j hj z hz).trans hss
  obtain ⟨S,hS⟩ := H.near_mark h.1 cG hy₀ hy (hs'.trans hss) hDs
  refine ⟨H.R,H.Rh,S,hS,?_,H.target_low hy₀ hy (hs'.trans hss) hDs,
    fun q q' r hr hrb => sizes H hΦ q q' r hr (hrb.trans hbc.le),fun _ hz => H.marking_qc hz⟩
  intro z hz
  refine (H.R_eq ?_).trans (N.far z hz)
  intro hlow
  obtain ⟨j,hj,hz',_⟩ := F.mem_all.1 hlow
  exact (hDs j hj z hz').not_ge hz

end MLC.Qc

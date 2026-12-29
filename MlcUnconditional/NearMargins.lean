import MlcUnconditional.NearMark

/-! Uniform margins for the marking in Section 13 of the independent preprint. -/

open Set Filter Topology Metric Complex NoWanderingDomains

namespace MLC.Qc
open MLC.Quadratic MLC.Research

variable {y₀ η : ℂ} {p : ℕ} {F : LevelFrame y₀ p} {χ χi : ℂ → ℂ} {t a b : ℝ}

/-- The constants work simultaneously for all the base maps near the parameter. -/
theorem exists_near_margins (X : Tube F η χ χi {w | green_function η w < t})
    (hb : 0 < b) (hba : b < a) (hat : a < t) :
    ∃ e > 0, ∃ m d : ℝ, ∀ᶠ y in 𝓝 y₀, NearSmall F η χ a b e y m d ∧
      ∀ {s : ℝ} {G : LevelFrame y p} {Θ : ℂ → ℂ}, NearBase F η χ a b s e y G Θ →
        ∀ z, Θ z ∈ lowD F η χ a → z ∈ lowD F η χ a := by
  have hp := F.two_le
  have op : ∀ r, IsOpen (F.all (lowD F η χ r)) := fun r =>
    isOpen_biUnion fun j hj => (F.isOpen j hj).inter
      ((continuous_iter_fc y₀ j).isOpen_preimage _ (lowD_open X r))
  have hy : y₀ ∈ F.all (lowD F η χ b) := F.mem_all.2
    ⟨p - 1, by omega, F.val_mem, F.iter_map (by omega) F.val_mem, by
      rw [X.val, green_self X.mem]; exact hb⟩
  have h0 : fc y₀ 0 ∈ F.all (lowD F η χ b) := by simpa [fc_eq] using hy
  obtain ⟨m, hm, hm'⟩ := Metric.mem_nhds_iff.1
    ((continuous_iter_fc y₀ 1).continuousAt.preimage_mem_nhds ((op b).mem_nhds h0))
  have low : ∀ w, fc y₀ w ∉ lowAll F η χ b → m ≤ ‖w‖ := by
    intro w hw
    by_contra! h
    have H : fc y₀ w ∈ F.all (lowD F η χ b) := hm' (by simpa [mem_ball] using h)
    obtain ⟨j,hj,h1,h2,h3⟩ := F.mem_all.1 H
    exact hw (F.mem_all.2 ⟨j,hj,h1,h2,le_of_lt h3⟩)
  have hc : IsCompact (lowAll F η χ (b / 2)) := by
    refine (finite_Iio p).isCompact_biUnion fun j hj => ?_
    let C := {z ∈ F.D 0 | green_function η (χ z) ≤ b / 2}
    have eq : F.part C j = F.g j '' C := by
      ext z
      constructor
      · exact fun h => ⟨_, h.2, F.g_iter j hj z h.1⟩
      · rintro ⟨w, hw, rfl⟩
        exact (F.g_mem_part hj hw.1).2 hw
    rw [eq]
    exact (X.compact_level (by linarith : b / 2 < t)).image_of_continuousOn
      ((F.g_cont j hj).mono (lvl_sub F η χ _))
  obtain ⟨r, hr, sep⟩ := hc.exists_thickening_subset_open (op (a / 2)) (by
    intro z hz
    obtain ⟨j,hj,h1,h2,h3⟩ := F.mem_all.1 hz
    exact F.mem_all.2 ⟨j,hj,h1,h2,by linarith⟩)
  obtain ⟨δ, hδ, buf⟩ := (X.compact_level (hba.trans hat)).exists_thickening_subset_open
    (lowD_open X a) (fun _ hz => ⟨hz.1, lt_of_le_of_lt hz.2 hba⟩)
  obtain ⟨d, hd, hd'⟩ := exists_between (show 0 < min (r / 3) (m / 2) by positivity)
  obtain ⟨dr, dm⟩ := lt_min_iff.mp hd'
  obtain ⟨e, he, he'⟩ := exists_between (show 0 < min δ (min d (m * d / 2)) by positivity)
  obtain ⟨eδ, ed, em⟩ := (lt_min_iff.trans (and_congr_right fun _ => lt_min_iff)).mp he'
  refine ⟨e, he, m, d, ?_⟩
  filter_upwards [ball_mem_nhds y₀ he] with y hy'
  have h : ‖y - y₀‖ < e := by simpa [mem_ball, dist_eq_norm] using hy'
  refine ⟨⟨hm, hd, low, by nlinarith, he.le, ed.le, (div_le_iff₀ hm).2 (by nlinarith),
    by linarith, ?_⟩, ?_⟩
  · intro z hz hz' u hu
    by_contra! hzu
    obtain ⟨j,hj,h1,h2,h3⟩ := F.mem_all.1 (sep (mem_thickening_iff.2
      ⟨u, hu, by rw [dist_eq_norm]; linarith⟩))
    cases j with
    | zero => exact hz ⟨h2,h3⟩
    | succ i => exact hz' i hj ⟨h1,h2,by linarith⟩
  · intro s G Θ N z hz
    by_cases h' : green_function η (χ (Θ z)) ≤ b
    · exact buf (mem_thickening_iff.2 ⟨Θ z, ⟨hz.1,h'⟩, by
        rw [dist_comm, dist_eq_norm]; exact lt_of_le_of_lt (N.near z) eδ⟩)
    · have eq := N.diffeo.homeo.injective (N.id_near _ hz.1 hz.2 (le_of_not_ge h'))
      rwa [← eq]

end MLC.Qc

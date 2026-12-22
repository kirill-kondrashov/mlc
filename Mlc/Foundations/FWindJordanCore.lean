import Mlc.Foundations.FWindJordanTools
/-!
# The separation half of the Jordan curve theorem in normalized position (Maehara's argument)

`jordan_normalized`: let `J₁, J₂` be paths from `-1` to `1` in the lens
`{|z - 1| ≤ 2, |z + 1| ≤ 2}` that pass through `±1` only at their endpoints (`EndsOnly`; e.g. arcs)
and meet only at `±1`. Then the complement of `J = J₁ ∪ J₂` is not connected. `jordan_core` is
the main step.

The proof follows R. Maehara, *The Jordan curve theorem via the Brouwer fixed point theorem*,
Amer. Math. Monthly 91 (1984), with the interleaved chords lemma (`not_avoid`, proved with
winding numbers) in place of Brouwer's theorem:

* let `k` be the highest point of `J` on the imaginary axis, `J_n` the arc containing it, and `l`
  the lowest point of `J_n` on the axis;
* the axis below `l` meets the other arc `J_s` (else the path `-4i → l → (J_n) → k → 4i` would
  avoid `J_s`); let `p` be the highest such point and `z₀` the midpoint of `[p, l]`, a point off
  `J`;
* if `z₀` could be joined to `10` off `J`, follow the path until it first leaves the rectangle
  `|Re| < 1, |Im| < 2` at a point `w`. If `Im w > 0`, the path `-4i → z₀ → w → 4i` avoids `J_n`;
  if `Im w < 0`, the path `-4i → w → z₀ → l → (J_n) → k → 4i` avoids `J_s`; both contradict
  `not_avoid`.
-/

open Complex Set Topology Metric Function
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

theorem segPath_re (a b : ℂ) (t : 𝕀) : (segPath a b t).re = a.re + t * (b.re - a.re) := by
  rw [segPath_apply]; simp

theorem segPath_im (a b : ℂ) (t : 𝕀) : (segPath a b t).im = a.im + t * (b.im - a.im) := by
  rw [segPath_apply]; simp

theorem between_of_segPath {x y : ℝ} (t : 𝕀) :
    min x y ≤ x + t * (y - x) ∧ x + t * (y - x) ≤ max x y := by
  have h0 := t.2.1; have h1 := t.2.2
  constructor
  · rcases le_total x y with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total x y with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

/-- A path from `-1` to `1` passing through `±1` only at its endpoints. -/
def EndsOnly (J : Path (-1 : ℂ) 1) : Prop := ∀ v, (J v = 1 ∨ J v = -1) → v = 0 ∨ v = 1

/-- An injective path from `-1` to `1` passes through `±1` only at its endpoints. -/
theorem endsOnly_of_injective {J : Path (-1 : ℂ) 1} (hJ : Injective J) : EndsOnly J := by
  rintro v (h | h)
  · right; exact hJ (by rw [h, J.target])
  · left; exact hJ (by rw [h, J.source])

/-- Interior points of such a path are different from `±1`. -/
theorem arc_ne_pm_one {J : Path (-1 : ℂ) 1} (hJ : EndsOnly J) {v : 𝕀} (h0 : v ≠ 0)
    (h1 : v ≠ 1) : J v ≠ 1 ∧ J v ≠ -1 := by
  constructor
  · intro h; rcases hJ v (Or.inl h) with h' | h'; exacts [h0 h', h1 h']
  · intro h; rcases hJ v (Or.inr h) with h' | h'; exacts [h0 h', h1 h']

theorem norm_le_four_of {w : ℂ} (hre : |w.re| ≤ 1) (him : |w.im| ≤ 3) : ‖w‖ ≤ 4 := by
  have h := sq_norm_eq w
  have h1 : w.re ^ 2 ≤ 1 := by nlinarith [abs_nonneg w.re, sq_abs w.re]
  have h2 : w.im ^ 2 ≤ 9 := by nlinarith [abs_nonneg w.im, sq_abs w.im]
  nlinarith [norm_nonneg w]

/-- The path `γ` stopped at time `t`. -/
def truncTo {x y : ℂ} (γ : Path x y) (t : 𝕀) : Path x (γ t) where
  toFun u := γ ⟨u * t, unitInterval.mul_mem u.2 t.2⟩
  continuous_toFun := by fun_prop
  source' := by
    have : (⟨(0 : 𝕀) * t, unitInterval.mul_mem (0 : 𝕀).2 t.2⟩ : 𝕀) = 0 := Subtype.ext (by simp)
    simp only [this, Path.source]
  target' := by
    have : (⟨(1 : 𝕀) * t, unitInterval.mul_mem (1 : 𝕀).2 t.2⟩ : 𝕀) = t := Subtype.ext (by simp)
    simp only [this]

theorem truncTo_mem {x y : ℂ} (γ : Path x y) (t u : 𝕀) :
    ∃ v : 𝕀, (v : ℝ) ≤ t ∧ truncTo γ t u = γ v :=
  ⟨_, by simp only; nlinarith [u.2.2, t.2.1], rfl⟩

set_option maxHeartbeats 4000000 in
theorem jordan_core (Jn Js : Path (-1 : ℂ) 1) (hn : EndsOnly Jn)
    (hnL : ∀ t, Jn t ∈ lens) (hsL : ∀ t, Js t ∈ lens)
    (hmeet : ∀ s t, Jn s = Js t → Jn s = 1 ∨ Jn s = -1)
    {tk : 𝕀} (hkre : (Jn tk).re = 0)
    (hkmax : ∀ z ∈ range Jn ∪ range Js, z.re = 0 → z.im ≤ (Jn tk).im) :
    ¬ IsPreconnected (range Jn ∪ range Js)ᶜ := by
  intro hconn
  set J := range Jn ∪ range Js with hJdef
  set k := Jn tk with hkdef
  have hJL : ∀ z ∈ J, z ∈ lens := by
    rintro z (⟨t, rfl⟩ | ⟨t, rfl⟩)
    exacts [hnL t, hsL t]
  -- points of the arcs on the axis are interior points, on one arc only
  have axis_param : ∀ {J' : Path (-1 : ℂ) 1} (t : 𝕀), (J' t).re = 0 → t ≠ 0 ∧ t ≠ 1 := by
    intro J' t ht
    constructor
    · rintro rfl; rw [J'.source] at ht; norm_num at ht
    · rintro rfl; rw [J'.target] at ht; norm_num at ht
  have axis_n_not_s : ∀ t, (Jn t).re = 0 → Jn t ∉ range Js := by
    rintro t ht ⟨u, hu⟩
    rcases hmeet t u hu.symm with h | h <;> rw [h] at ht <;> norm_num at ht
  have axis_s_not_n : ∀ t, (Js t).re = 0 → Js t ∉ range Jn := by
    rintro t ht ⟨u, hu⟩
    have := axis_n_not_s u (by rw [hu]; exact ht)
    exact this ⟨t, hu.symm⟩
  -- compactness
  have hJn_c : IsCompact (range Jn) := isCompact_range Jn.continuous
  have hJs_c : IsCompact (range Js) := isCompact_range Js.continuous
  have hJc : IsCompact J := hJn_c.union hJs_c
  have hax : IsClosed {z : ℂ | z.re = 0} := isClosed_eq continuous_re continuous_const
  -- the lowest point `l` of `Jn` on the axis
  obtain ⟨l, ⟨hlJ, hlre⟩, hlmin⟩ := (hJn_c.inter_right hax).exists_isMinOn
    ⟨k, ⟨tk, rfl⟩, hkre⟩ continuous_im.continuousOn
  obtain ⟨tl, rfl⟩ := hlJ
  simp only [mem_ofPred_eq] at hlre
  have hlmin' : ∀ t, (Jn t).re = 0 → (Jn tl).im ≤ (Jn t).im := fun t ht =>
    hlmin ⟨⟨t, rfl⟩, ht⟩
  -- the sub-arc of `Jn` from `l` to `k`
  let A : Path (Jn tl) k := subpath Jn tl tk
  have hA_good : ∀ u, A u ∈ lens ∧ A u ≠ 1 ∧ A u ≠ -1 ∧ A u ∉ range Js := by
    intro u
    obtain ⟨v, hv1, hv2, hv⟩ := subpath_mem Jn tl tk u
    have htl := axis_param (J' := Jn) tl hlre
    have htk := axis_param (J' := Jn) tk hkre
    have hv0 : v ≠ 0 := by
      intro h; rw [h] at hv1
      have : (0 : ℝ) < min (tl : ℝ) tk := lt_min
        (lt_of_le_of_ne tl.2.1 (fun h' => htl.1 (Subtype.ext h'.symm)))
        (lt_of_le_of_ne tk.2.1 (fun h' => htk.1 (Subtype.ext h'.symm)))
      exact absurd hv1 (not_le.mpr (by simpa using this))
    have hv1' : v ≠ 1 := by
      intro h; rw [h] at hv2
      have : max (tl : ℝ) tk < 1 := max_lt
        (lt_of_le_of_ne tl.2.2 (fun h' => htl.2 (Subtype.ext h')))
        (lt_of_le_of_ne tk.2.2 (fun h' => htk.2 (Subtype.ext h')))
      exact absurd hv2 (not_le.mpr (by simpa using this))
    obtain ⟨hp1, hm1⟩ := arc_ne_pm_one hn hv0 hv1'
    rw [hv]
    refine ⟨hnL v, hp1, hm1, ?_⟩
    rintro ⟨u', hu'⟩
    rcases hmeet v u' hu'.symm with h | h
    exacts [hp1 h, hm1 h]
  -- the vertical segment from `k` up to `4i`
  let Ktop : Path k (((4 : ℝ) : ℂ) * I) := segPath k _
  have hk_lens := hnL tk
  have hl_lens := hnL tl
  obtain ⟨-, hkim, hkn, -⟩ := lens_facts hk_lens
  obtain ⟨-, hlim, hln, -⟩ := lens_facts hl_lens
  have hKtop : ∀ u, ‖Ktop u‖ ≤ 4 ∧ OffExt (Ktop u) ∧ Ktop u ∉ range Js := by
    intro u
    have hre : (Ktop u).re = 0 := by simp [Ktop, segPath_re, hkre]
    have him : k.im ≤ (Ktop u).im := by
      rw [segPath_im]; simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero]
      have := abs_le.mp hkim
      nlinarith [u.2.1]
    refine ⟨norm_segPath_le (hkn.trans (by norm_num)) (by simp) u, Or.inr (by simp [hre]), ?_⟩
    rintro ⟨u', hu'⟩
    have h1 := hkmax _ (Or.inr ⟨u', rfl⟩) (by rw [hu']; exact hre)
    rw [hu'] at h1
    have heq : Ktop u = k := Complex.ext (by rw [hre, hkre]) (le_antisymm h1 him)
    exact axis_n_not_s tk hkre ⟨u', hu'.trans heq⟩
  -- Step 1: the axis below `l` meets `Js`
  have step1 : ∃ z ∈ range Js, z.re = 0 ∧ z.im ≤ (Jn tl).im := by
    by_contra hno
    push Not at hno
    let P₁ : Path (-((4 : ℝ) : ℂ) * I) (((4 : ℝ) : ℂ) * I) :=
      (segPath (-((4 : ℝ) : ℂ) * I) (Jn tl)).trans (A.trans Ktop)
    have hgood : ∀ t, ‖P₁ t‖ ≤ 4 ∧ OffExt (P₁ t) ∧ P₁ t ∉ range Js := by
      refine forall_trans (P := fun w => ‖w‖ ≤ 4 ∧ OffExt w ∧ w ∉ range Js) ?_
        (forall_trans (P := fun w => ‖w‖ ≤ 4 ∧ OffExt w ∧ w ∉ range Js) ?_ hKtop)
      · intro u
        have hre : (segPath (-((4 : ℝ) : ℂ) * I) (Jn tl) u).re = 0 := by
          simp [segPath_re, hlre]
        have him : (segPath (-((4 : ℝ) : ℂ) * I) (Jn tl) u).im ≤ (Jn tl).im := by
          rw [segPath_im]; simp only [neg_mul, neg_im, mul_im, ofReal_re, I_im, mul_one,
            ofReal_im, I_re, mul_zero]
          have := abs_le.mp hlim
          nlinarith [u.2.2]
        refine ⟨norm_segPath_le (by simp) (hln.trans (by norm_num)) u,
          Or.inr (by rw [hre]; norm_num), ?_⟩
        rintro ⟨u', hu'⟩
        have := hno _ ⟨u', rfl⟩ (by rw [hu']; exact hre)
        rw [hu'] at this
        linarith
      · intro u
        obtain ⟨hL, h1, h2, h3⟩ := hA_good u
        exact ⟨(lens_facts hL).2.2.1.trans (by norm_num),
          offExt_of (lens_facts hL).1 h1 h2, h3⟩
    exact not_avoid Js hsL P₁ (fun t => (hgood t).1) (fun t => (hgood t).2.1)
      (fun t s h => (hgood t).2.2 ⟨s, h.symm⟩)
  -- the highest point `p` of `Js` on the axis below `l`
  have hZs : IsCompact (range Js ∩ {z : ℂ | z.re = 0} ∩ {z : ℂ | z.im ≤ (Jn tl).im}) :=
    (hJs_c.inter_right hax).inter_right (isClosed_le continuous_im continuous_const)
  obtain ⟨z₁, hz₁J, hz₁re, hz₁im⟩ := step1
  obtain ⟨p, ⟨⟨hpJ, hpre⟩, hpim⟩, hpmax⟩ := hZs.exists_isMaxOn ⟨z₁, ⟨hz₁J, hz₁re⟩, hz₁im⟩
    continuous_im.continuousOn
  simp only [mem_ofPred_eq] at hpim hpre
  have hpmax' : ∀ z ∈ range Js, z.re = 0 → z.im ≤ (Jn tl).im → z.im ≤ p.im := fun z hz hre him =>
    hpmax ⟨⟨hz, hre⟩, him⟩
  have hplt : p.im < (Jn tl).im := by
    refine lt_of_le_of_ne hpim (fun h => ?_)
    have : p = Jn tl := Complex.ext (by rw [hpre, hlre]) h
    obtain ⟨u, hu⟩ := hpJ
    exact axis_s_not_n u (by rw [hu]; exact hpre) ⟨tl, by rw [hu, this]⟩
  have hp_lens : p ∈ lens := by obtain ⟨u, hu⟩ := hpJ; rw [← hu]; exact hsL u
  obtain ⟨-, hpim', hpn, -⟩ := lens_facts hp_lens
  -- the point `z₀`
  set z₀ : ℂ := (((p.im + (Jn tl).im) / 2 : ℝ) : ℂ) * I with hz₀
  have hz₀re : z₀.re = 0 := by simp [hz₀]
  have hz₀im : z₀.im = (p.im + (Jn tl).im) / 2 := by simp [hz₀]
  have hz₀J : z₀ ∉ J := by
    rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · have := hlmin' t (by rw [ht]; exact hz₀re)
      rw [ht, hz₀im] at this; linarith
    · have := hpmax' z₀ ⟨t, ht⟩ hz₀re (by rw [hz₀im]; linarith)
      rw [hz₀im] at this; linarith
  -- a path from `z₀` to `10` off `J`
  have hJo : IsOpen Jᶜ := hJc.isClosed.isOpen_compl
  have h10 : (10 : ℂ) ∉ J := fun h => by
    have := (lens_facts (hJL _ h)).2.2.1; norm_num at this
  have hpc : IsPathConnected Jᶜ :=
    hJo.isConnected_iff_isPathConnected.mp ⟨⟨z₀, hz₀J⟩, hconn⟩
  have hj := hpc.joinedIn z₀ hz₀J 10 h10
  obtain ⟨α, hαJ⟩ : ∃ α : Path z₀ 10, ∀ t, α t ∉ J :=
    ⟨hj.somePath, fun t => hj.somePath_mem t⟩
  -- first exit from the rectangle
  let φ : 𝕀 → ℝ := fun t => max (|(α t).re| - 1) (|(α t).im| - 2)
  have hφc : Continuous φ := by fun_prop
  have hφ0 : φ 0 < 0 := by
    simp only [φ, Path.source, hz₀re, hz₀im, abs_zero]
    refine max_lt (by norm_num) ?_
    have h1 := abs_le.mp hpim'; have h2 := abs_le.mp hlim
    have : |(p.im + (Jn tl).im) / 2| < 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hφ1 : 0 ≤ φ 1 := by
    simp only [φ, Path.target]
    norm_num
  set S : Set 𝕀 := {t | 0 ≤ φ t} with hS
  have hSc : IsCompact S := (isClosed_le continuous_const hφc).isCompact
  obtain ⟨ts, hts, htsmin⟩ := hSc.exists_isMinOn ⟨1, hφ1⟩ continuous_subtype_val.continuousOn
  have hts' : 0 ≤ φ ts := hts
  have hbefore : ∀ t : 𝕀, (t : ℝ) < ts → φ t < 0 := fun t ht => by
    by_contra h; push Not at h
    exact absurd ht (not_lt.mpr (htsmin (show t ∈ S from h)))
  have hts0 : φ ts = 0 := by
    let ψ : ℝ → ℝ := fun x => φ (Set.projIcc 0 1 zero_le_one x)
    have hψ : Continuous ψ := hφc.comp continuous_projIcc
    have hψ0 : ψ 0 = φ 0 := by simp only [ψ, Set.projIcc_left]; rfl
    have hψts : ψ ts = φ ts := by simp only [ψ, Set.projIcc_val]
    obtain ⟨c, hc, hψc⟩ := intermediate_value_Icc ts.2.1 hψ.continuousOn
      (show (0 : ℝ) ∈ Icc (ψ 0) (ψ ts) from ⟨by rw [hψ0]; exact hφ0.le, by rw [hψts]; exact hts'⟩)
    have hc1 : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans ts.2.2⟩
    have hψc' : ψ c = φ ⟨c, hc1⟩ := by simp only [ψ, Set.projIcc_of_mem _ hc1]
    have hmem : (⟨c, hc1⟩ : 𝕀) ∈ S := by
      show 0 ≤ φ _; rw [← hψc', hψc]
    have hle : (ts : ℝ) ≤ c := htsmin hmem
    have hceq : (⟨c, hc1⟩ : 𝕀) = ts := Subtype.ext (le_antisymm hc.2 hle)
    rw [← hceq, ← hψc', hψc]
  obtain ⟨w, hwdef⟩ : ∃ w, α ts = w := ⟨_, rfl⟩
  have hts0' : max (|w.re| - 1) (|w.im| - 2) = 0 := by rw [← hwdef]; exact hts0
  have hw_re : |w.re| ≤ 1 := by
    have := le_max_left (|w.re| - 1) (|w.im| - 2); linarith
  have hw_im : |w.im| ≤ 2 := by
    have := le_max_right (|w.re| - 1) (|w.im| - 2); linarith
  have hw_edge : |w.re| < 1 → |w.im| = 2 := by
    intro h
    rcases max_choice (|w.re| - 1) (|w.im| - 2) with h' | h' <;> rw [h'] at hts0' <;> linarith
  have hwJ : w ∉ J := hwdef ▸ hαJ ts
  have h1J : (1 : ℂ) ∈ J := Or.inl ⟨1, Jn.target⟩
  have hm1J : (-1 : ℂ) ∈ J := Or.inl ⟨0, Jn.source⟩
  have hw1 : w ≠ 1 := fun h => hwJ (h ▸ h1J)
  have hwm1 : w ≠ -1 := fun h => hwJ (h ▸ hm1J)
  have hwim : w.im ≠ 0 := by
    rcases offExt_of hw_re hw1 hwm1 with h | h
    · exact h
    · have := hw_edge h; intro h0; rw [h0, abs_zero] at this; norm_num at this
  -- the truncated path and its points
  let α' : Path z₀ w := (truncTo α ts).cast rfl hwdef.symm
  have hα'_good : ∀ u, |(α' u).re| ≤ 1 ∧ |(α' u).im| ≤ 2 ∧ α' u ∉ J := by
    intro u
    obtain ⟨v, hv, hv'⟩ := truncTo_mem α ts u
    rw [show α' u = α v from hv']
    refine ⟨?_, ?_, hαJ v⟩
    · rcases hv.lt_or_eq with h | h
      · have := hbefore v h; have := le_max_left (|(α v).re| - 1) (|(α v).im| - 2)
        simp only [φ] at *; linarith
      · rw [show v = ts from Subtype.ext h, hwdef]; exact hw_re
    · rcases hv.lt_or_eq with h | h
      · have := hbefore v h; have := le_max_right (|(α v).re| - 1) (|(α v).im| - 2)
        simp only [φ] at *; linarith
      · rw [show v = ts from Subtype.ext h, hwdef]; exact hw_im
  have hα'_good' : ∀ (X : Set ℂ), X ⊆ J → ∀ u, ‖α' u‖ ≤ 4 ∧ OffExt (α' u) ∧ α' u ∉ X := by
    intro X hX u
    obtain ⟨h1, h2, h3⟩ := hα'_good u
    exact ⟨norm_le_four_of h1 (by linarith), offExt_of h1 (fun h => h3 (h ▸ h1J))
      (fun h => h3 (h ▸ hm1J)), fun h => h3 (hX h)⟩
  -- vertical escape segments from `w` miss `J`
  have up_notJ : ∀ v : ℂ, v.re = w.re → w.im ≤ v.im → 0 < w.im → v ∉ J := by
    intro v hre him hpos hvJ
    obtain ⟨-, h2, -, h4⟩ := lens_facts (hJL v hvJ)
    by_cases hw1' : |w.re| = 1
    · rcases h4 (by rw [hre]; exact hw1') with h | h <;> rw [h] at him <;> simp at him <;>
        linarith
    · have := hw_edge (lt_of_le_of_ne hw_re hw1')
      rw [abs_of_pos hpos] at this
      have := (abs_le.mp h2).2; linarith
  have down_notJ : ∀ v : ℂ, v.re = w.re → v.im ≤ w.im → w.im < 0 → v ∉ J := by
    intro v hre him hneg hvJ
    obtain ⟨-, h2, -, h4⟩ := lens_facts (hJL v hvJ)
    by_cases hw1' : |w.re| = 1
    · rcases h4 (by rw [hre]; exact hw1') with h | h <;> rw [h] at him <;> simp at him <;>
        linarith
    · have := hw_edge (lt_of_le_of_ne hw_re hw1')
      rw [abs_of_neg hneg] at this
      have := (abs_le.mp h2).1; linarith
  have hz₀n : ‖z₀‖ ≤ 2 := by
    rw [hz₀, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := abs_le.mp hpim'; have h2 := abs_le.mp hlim
    constructor <;> linarith
  have hJnJ : range Jn ⊆ J := subset_union_left
  have hJsJ : range Js ⊆ J := subset_union_right
  rcases lt_or_gt_of_ne hwim with hneg | hpos
  · -- `Im w < 0`: a path from `-4i` to `4i` avoiding `Js`
    obtain ⟨q', hq'⟩ : ∃ q' : ℂ, q' = (w.re : ℂ) + (-(3 : ℝ) : ℂ) * I := ⟨_, rfl⟩
    have hq're : q'.re = w.re := by rw [hq']; simp
    have hq'im : q'.im = -3 := by rw [hq']; simp
    let P₃ : Path (-((4 : ℝ) : ℂ) * I) (((4 : ℝ) : ℂ) * I) :=
      (segPath (-((4 : ℝ) : ℂ) * I) q').trans ((segPath q' w).trans
        (α'.symm.trans ((segPath z₀ (Jn tl)).trans (A.trans Ktop))))
    have hq'n : ‖q'‖ ≤ 4 := norm_le_four_of (by rw [hq're]; exact hw_re) (by rw [hq'im]; norm_num)
    have hwn : ‖w‖ ≤ 4 := norm_le_four_of hw_re (by linarith)
    have hgood : ∀ t, ‖P₃ t‖ ≤ 4 ∧ OffExt (P₃ t) ∧ P₃ t ∉ range Js := by
      refine forall_trans (P := fun v => ‖v‖ ≤ 4 ∧ OffExt v ∧ v ∉ range Js) ?_
        (forall_trans (P := fun v => ‖v‖ ≤ 4 ∧ OffExt v ∧ v ∉ range Js) ?_
        (forall_trans (P := fun v => ‖v‖ ≤ 4 ∧ OffExt v ∧ v ∉ range Js)
          (forall_symm (P := fun v => ‖v‖ ≤ 4 ∧ OffExt v ∧ v ∉ range Js) (hα'_good' _ hJsJ))
        (forall_trans (P := fun v => ‖v‖ ≤ 4 ∧ OffExt v ∧ v ∉ range Js) ?_
        (forall_trans (P := fun v => ‖v‖ ≤ 4 ∧ OffExt v ∧ v ∉ range Js) ?_ hKtop))))
      · intro u
        have him : (segPath (-((4 : ℝ) : ℂ) * I) q' u).im ≤ -3 := by
          rw [segPath_im, hq'im]; simp only [neg_mul, neg_im, mul_im, ofReal_re, I_im, mul_one,
            ofReal_im, I_re, mul_zero]
          nlinarith [u.2.2]
        refine ⟨norm_segPath_le (by simp) hq'n u, Or.inl (by linarith), fun h => ?_⟩
        obtain ⟨-, h2, -, -⟩ := lens_facts (hJL _ (hJsJ h))
        have := (abs_le.mp h2).1; linarith
      · intro u
        have hre : (segPath q' w u).re = w.re := by rw [segPath_re, hq're]; ring
        have him : (segPath q' w u).im ≤ w.im := by
          rw [segPath_im, hq'im]; nlinarith [u.2.2, abs_le.mp hw_im]
        refine ⟨norm_segPath_le hq'n hwn u, Or.inl (by linarith),
          fun h => down_notJ _ hre him hneg (hJsJ h)⟩
      · intro u
        have hre : (segPath z₀ (Jn tl) u).re = 0 := by rw [segPath_re, hz₀re, hlre]; ring
        have him : z₀.im ≤ (segPath z₀ (Jn tl) u).im ∧ (segPath z₀ (Jn tl) u).im ≤ (Jn tl).im := by
          rw [segPath_im, hz₀im]; constructor <;> nlinarith [u.2.1, u.2.2]
        refine ⟨norm_segPath_le (hz₀n.trans (by norm_num)) (hln.trans (by norm_num)) u,
          Or.inr (by rw [hre]; norm_num), fun h => ?_⟩
        have := hpmax' _ h hre him.2
        rw [hz₀im] at him; linarith [him.1]
      · intro u
        obtain ⟨hL, h1, h2, h3⟩ := hA_good u
        exact ⟨(lens_facts hL).2.2.1.trans (by norm_num), offExt_of (lens_facts hL).1 h1 h2, h3⟩
    exact not_avoid Js hsL P₃ (fun t => (hgood t).1) (fun t => (hgood t).2.1)
      (fun t s h => (hgood t).2.2 ⟨s, h.symm⟩)
  · -- `Im w > 0`: a path from `-4i` to `4i` avoiding `Jn`
    obtain ⟨q, hq⟩ : ∃ q : ℂ, q = (w.re : ℂ) + ((3 : ℝ) : ℂ) * I := ⟨_, rfl⟩
    have hqre : q.re = w.re := by rw [hq]; simp
    have hqim : q.im = 3 := by rw [hq]; simp
    let P₂ : Path (-((4 : ℝ) : ℂ) * I) (((4 : ℝ) : ℂ) * I) :=
      (segPath (-((4 : ℝ) : ℂ) * I) z₀).trans (α'.trans
        ((segPath w q).trans (segPath q (((4 : ℝ) : ℂ) * I))))
    have hqn : ‖q‖ ≤ 4 := norm_le_four_of (by rw [hqre]; exact hw_re) (by rw [hqim]; norm_num)
    have hwn : ‖w‖ ≤ 4 := norm_le_four_of hw_re (by linarith)
    have hgood : ∀ t, ‖P₂ t‖ ≤ 4 ∧ OffExt (P₂ t) ∧ P₂ t ∉ range Jn := by
      refine forall_trans (P := fun v => ‖v‖ ≤ 4 ∧ OffExt v ∧ v ∉ range Jn) ?_
        (forall_trans (P := fun v => ‖v‖ ≤ 4 ∧ OffExt v ∧ v ∉ range Jn) (hα'_good' _ hJnJ)
        (forall_trans (P := fun v => ‖v‖ ≤ 4 ∧ OffExt v ∧ v ∉ range Jn) ?_ ?_))
      · intro u
        have hre : (segPath (-((4 : ℝ) : ℂ) * I) z₀ u).re = 0 := by
          rw [segPath_re, hz₀re]; simp
        have him : (segPath (-((4 : ℝ) : ℂ) * I) z₀ u).im ≤ z₀.im := by
          rw [segPath_im, hz₀im]; simp only [neg_mul, neg_im, mul_im, ofReal_re, I_im, mul_one,
            ofReal_im, I_re, mul_zero]
          have h1 := abs_le.mp hpim'; have h2 := abs_le.mp hlim
          nlinarith [u.2.2]
        refine ⟨norm_segPath_le (by simp) (hz₀n.trans (by norm_num)) u,
          Or.inr (by rw [hre]; norm_num), ?_⟩
        rintro ⟨t, ht⟩
        have := hlmin' t (by rw [ht]; exact hre)
        rw [ht] at this
        rw [hz₀im] at him
        linarith
      · intro u
        have hre : (segPath w q u).re = w.re := by rw [segPath_re, hqre]; ring
        have him : w.im ≤ (segPath w q u).im := by
          rw [segPath_im, hqim]; nlinarith [u.2.1, abs_le.mp hw_im]
        refine ⟨norm_segPath_le hwn hqn u, Or.inl (by linarith),
          fun h => up_notJ _ hre him hpos (hJnJ h)⟩
      · intro u
        have him : 3 ≤ (segPath q (((4 : ℝ) : ℂ) * I) u).im := by
          rw [segPath_im, hqim]; simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re,
            mul_zero]
          nlinarith [u.2.1]
        refine ⟨norm_segPath_le hqn (by simp) u, Or.inl (by linarith), fun h => ?_⟩
        obtain ⟨-, h2, -, -⟩ := lens_facts (hJL _ (hJnJ h))
        have := (abs_le.mp h2).2; linarith
    exact not_avoid Jn hnL P₂ (fun t => (hgood t).1) (fun t => (hgood t).2.1)
      (fun t s h => (hgood t).2.2 ⟨s, h.symm⟩)

/-- **Separation half of the Jordan curve theorem, normalized position**: two paths from `-1`
to `1` in the lens `{|z - 1| ≤ 2, |z + 1| ≤ 2}`, passing through `±1` only at their endpoints
and meeting only at `±1`, have a disconnected complement. -/
theorem jordan_normalized (J₁ J₂ : Path (-1 : ℂ) 1) (h₁ : EndsOnly J₁) (h₂ : EndsOnly J₂)
    (hL₁ : ∀ t, J₁ t ∈ lens) (hL₂ : ∀ t, J₂ t ∈ lens)
    (hmeet : ∀ s t, J₁ s = J₂ t → J₁ s = 1 ∨ J₁ s = -1) :
    ¬ IsPreconnected (range J₁ ∪ range J₂)ᶜ := by
  -- `J₁` meets the imaginary axis
  have hax1 : ∃ t, (J₁ t).re = 0 := by
    by_contra hno
    push Not at hno
    let P : Path (-((4 : ℝ) : ℂ) * I) (((4 : ℝ) : ℂ) * I) := segPath _ _
    have hre : ∀ u, (P u).re = 0 := fun u => by simp [P, segPath_re]
    exact not_avoid J₁ hL₁ P (fun u => norm_segPath_le (by simp) (by simp) u)
      (fun u => Or.inr (by rw [hre]; norm_num)) (fun u s h => hno s (h ▸ hre u))
  obtain ⟨t₀, ht₀⟩ := hax1
  have hc : IsCompact ((range J₁ ∪ range J₂) ∩ {z : ℂ | z.re = 0}) :=
    ((isCompact_range J₁.continuous).union (isCompact_range J₂.continuous)).inter_right
      (isClosed_eq continuous_re continuous_const)
  obtain ⟨k, ⟨hkJ, hkre⟩, hkmax⟩ := hc.exists_isMaxOn ⟨J₁ t₀, Or.inl ⟨t₀, rfl⟩, ht₀⟩
    continuous_im.continuousOn
  simp only [mem_ofPred_eq] at hkre
  rcases hkJ with ⟨tk, rfl⟩ | ⟨tk, rfl⟩
  · exact jordan_core J₁ J₂ h₁ hL₁ hL₂ hmeet hkre (fun z hz hzre => hkmax ⟨hz, hzre⟩)
  · rw [union_comm]
    refine jordan_core J₂ J₁ h₂ hL₂ hL₁ (fun s t h => ?_) hkre
      (fun z hz hzre => hkmax ⟨by rw [union_comm]; exact hz, hzre⟩)
    rw [h]
    exact hmeet t s h.symm

end MLC.Foundations.Wind

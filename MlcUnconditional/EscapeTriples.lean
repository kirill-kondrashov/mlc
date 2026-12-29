import MlcUnconditional.OwnConverse
import MlcUnconditional.EscapeBand

/-!
# Three separated escaping parameters in a test domain
-/

open Set Metric Complex Filter Topology
open scoped Real
namespace MLC.Necklace
open MLC.Quadratic
noncomputable section

def escaping (U : Set ℂ) (m : ℕ) := {x ∈ U | 4 < ‖orbit x 0 m‖}

def separations (S : Set ℂ) : Set ℝ :=
  {r | ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, r = min (dist x y) (min (dist x z) (dist y z))}

def sepThree (S : Set ℂ) := sSup (separations S)

def escapeSup (U : Set ℂ) (q : ℕ) :=
  sSup {r | ∃ m ≥ q, r = sepThree (escaping U m)}

lemma three_nn (S : Set ℂ) : 0 ≤ sepThree S := by
  apply Real.sSup_nonneg
  rintro _ ⟨_,_,_,_,_,_,rfl⟩
  positivity

lemma three_bdd {S U : Set ℂ} (h : S ⊆ U) (hu : Bornology.IsBounded U) :
    diam U ∈ upperBounds (separations S) := by
  rintro _ ⟨x,hx,y,hy,_,_,rfl⟩
  exact (min_le_left _ _).trans (dist_le_diam_of_mem hu (h hx) (h hy))

lemma escapeSup_nn (U : Set ℂ) (q : ℕ) : 0 ≤ escapeSup U q := by
  apply Real.sSup_nonneg
  rintro _ ⟨_,_,rfl⟩
  exact three_nn _

lemma le_escapeSup {U : Set ℂ} (hu : Bornology.IsBounded U) {q m : ℕ} (hm : q ≤ m) :
    sepThree (escaping U m) ≤ escapeSup U q := by
  refine le_csSup ⟨diam U, ?_⟩ ⟨m,hm,rfl⟩
  rintro _ ⟨n,_,rfl⟩
  exact Real.sSup_le (three_bdd (S := escaping U n) (fun _ hx => hx.1) hu) diam_nonneg

lemma eventually_escapes {x : ℂ} (hx : x ∉ MandelbrotSet) :
    ∀ᶠ m in atTop, 4 < ‖orbit x 0 m‖ := by
  have he : ∃ n, R x < ‖orbit x 0 n‖ := by
    by_contra! h
    exact hx ⟨R x,h⟩
  obtain ⟨n,hn⟩ := he
  exact eventually_atTop.2 (escape_lemma n hn 4)

lemma exterior_slice {U : Set ℂ} (hu : Bornology.IsBounded U)
    (hf : (MandelbrotSet ∩ frontier U).Finite)
    {e : ℂ} (hen : ‖e‖ = 1) {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ∃ z ∈ closure U, (e*z).re = t) :
    ∃ x ∈ U, x ∉ MandelbrotSet ∧ (e*x).re ∈ Ioo a b := by
  let l := fun z : ℂ => (e*z).re
  obtain ⟨t,ht,ht'⟩ := (Ioo_infinite hab).exists_notMem_finite (hf.image l)
  obtain ⟨z,hz,hzt⟩ := h t ht
  have hee : e * (starRingEnd ℂ) e = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hen]; simp
  obtain ⟨s, hs⟩ := exists_frontier_on_line hu.isCompact_closure hz (w := I * (starRingEnd ℂ) e)
    (by rw [norm_mul, RCLike.norm_conj, hen, Complex.norm_I, one_mul])
  let g := z + s * (I * (starRingEnd ℂ) e)
  have hg : l g = t := by
    have h1 : e * g = e * z + s * I * (e * (starRingEnd ℂ) e) := by unfold g; ring
    unfold l
    rw [h1, hee, ← hzt, mul_one, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have hg' : g ∈ frontier U := frontier_closure_subset hs
  have hgm : g ∉ MandelbrotSet := fun hm => ht' ⟨g,⟨hm,hg'⟩,hg⟩
  have hl : Continuous l := by unfold l; fun_prop
  have ho := isClosed_mandelbrot.isOpen_compl.inter ((isOpen_Ioo (a := a) (b := b)).preimage hl)
  obtain ⟨p,hp,hpu⟩ := ((_root_.mem_closure_iff).1 (frontier_subset_closure hg'))
    _ ho ⟨hgm, show l g ∈ Ioo a b by rwa [hg]⟩
  exact ⟨p,hpu,hp.1,hp.2⟩

theorem half_diam_le_escapeSup {K U : Set ℂ} (hu : Bornology.IsBounded U)
    (hf : (MandelbrotSet ∩ frontier U).Finite) (hk : K ⊆ closure U)
    (hc : IsPreconnected K) (q : ℕ) : diam K / 2 ≤ escapeSup U q := by
  let B := escapeSup U q
  have hb : 0 ≤ B := escapeSup_nn _ _
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply diam_le_of_forall_dist_le (by exact mul_nonneg hb (by norm_num))
  intro u hu' v hv'
  by_contra! h
  change B * 2 < dist u v at h
  have huv : u ≠ v := by intro e; rw [e,dist_self] at h; linarith
  set e : ℂ := (starRingEnd ℂ) (v - u) / ‖v - u‖ with he
  have hd : 0 < ‖v - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huv.symm)
  have hen : ‖e‖ = 1 := by rw [he, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hd.ne']
  let l : ℂ → ℝ := fun z => (e * z).re
  have hl : Continuous l := by fun_prop
  have hl1 : ∀ z w, |l z - l w| ≤ dist z w := fun z w => by
    have : l z - l w = (e * (z - w)).re := by simp only [l, mul_sub, Complex.sub_re]
    rw [this, dist_eq_norm]
    calc |(e * (z - w)).re| ≤ ‖e * (z - w)‖ := Complex.abs_re_le_norm _
      _ = ‖z - w‖ := by rw [norm_mul, hen, one_mul]
  have hluv : l v - l u = dist u v := by
    have h1 : l v - l u = (e * (v - u)).re := by simp only [l, mul_sub, Complex.sub_re]
    have h2 : e * (v - u) = ((‖v - u‖ : ℝ) : ℂ) := by
      rw [he, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      field_simp
    rw [h1, h2, Complex.ofReal_re, dist_comm, dist_eq_norm]
  have find (a b : ℝ) (ha : l u ≤ a) (hab : a < b) (hb' : b ≤ l v) :
      ∃ x ∈ U, x ∉ MandelbrotSet ∧ l x ∈ Ioo a b := by
    apply exterior_slice hu hf hen hab
    intro t ht
    obtain ⟨z,hz,hzt⟩ := hc.intermediate_value hu' hv' hl.continuousOn
      (show t ∈ Icc (l u) (l v) from ⟨ha.trans ht.1.le,ht.2.le.trans hb'⟩)
    exact ⟨z,hk hz,hzt⟩
  let d := (dist u v - 2*B)/3
  obtain ⟨x,hx,hxm,_,hx'⟩ := find (l u) (l u+d) le_rfl (by unfold d; linarith) (by unfold d; linarith)
  obtain ⟨y,hy,hym,hy₁,hy₂⟩ := find (l u+d+B) (l v-d-B)
    (by unfold d; linarith) (by unfold d; linarith) (by unfold d; linarith)
  obtain ⟨z,hz,hzm,hz',_⟩ := find (l v-d) (l v) (by unfold d; linarith) (by unfold d; linarith) le_rfl
  obtain ⟨m,hm,mx,my,mz⟩ := ((eventually_ge_atTop q).and
    ((eventually_escapes hxm).and ((eventually_escapes hym).and (eventually_escapes hzm)))).exists
  have hs : min (dist x y) (min (dist x z) (dist y z)) ∈ separations (escaping U m) :=
    ⟨x,⟨hx,mx⟩,y,⟨hy,my⟩,z,⟨hz,mz⟩,rfl⟩
  have hle : min (dist x y) (min (dist x z) (dist y z)) ≤ B :=
    (le_csSup ⟨diam U,three_bdd (S := escaping U m) (fun _ hw => hw.1) hu⟩ hs).trans (le_escapeSup hu hm)
  have aux (a b : ℂ) : l b - l a ≤ dist a b := by linarith [neg_le_abs (l a - l b), hl1 a b]
  exact (not_lt_of_ge hle) (lt_min (by linarith [aux x y])
    (lt_min (by linarith [aux x z]) (by linarith [aux y z])))

def height (k : ℕ) : ℝ := 1 / 2^k

lemma height_pos (k : ℕ) : 0 < height k := by unfold height; positivity

lemma height_le (k : ℕ) : height k ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

lemma height_succ (k : ℕ) : height (k+1) = height k / 2 := by
  rw [height,height,pow_succ,div_div]

lemma height_anti : Antitone height := antitone_nat_of_succ_le fun k => by
  rw [height_succ]; linarith [height_pos k]

lemma height_lt_green_of_escape {x : ℂ} {m : ℕ} (h : 4 < ‖orbit x 0 m‖) :
    height m < greenM x := by
  have hx : ‖x‖ ≤ ‖orbit x 0 m‖ := by
    by_cases h' : ‖x‖ ≤ 4
    · exact h'.trans h.le
    have hg (n : ℕ) : ‖x‖ ≤ ‖orbit x 0 (n+1)‖ := by
      induction n with
      | zero => simp [orbit_succ,fc]
      | succ n ih =>
        rw [orbit_succ]
        exact le_trans (by nlinarith) (norm_fc_ge_norm_sq_sub_norm_c x (orbit x 0 (n+1)))
    cases m with
    | zero => norm_num at h
    | succ m => exact hg m
  let z := orbit x 0 (m+1)
  have hz : ‖orbit x 0 m‖^2 - ‖x‖ ≤ ‖z‖ := by
    unfold z; rw [orbit_succ]; exact norm_fc_ge_norm_sq_sub_norm_c _ _
  have hz₁ : 12 < ‖z‖ := by nlinarith
  have hz₂ : 1 + ‖x‖ < ‖z‖ := by nlinarith
  have hl := green_ge_log_of_norm (c := x) (w := z) (max_lt (by linarith) hz₂)
  have hd : 3 * ‖x‖ / ‖z‖ ≤ 3 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hlog : 1 < Real.log (‖z‖ - 3 * ‖x‖ / ‖z‖) :=
    (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  unfold z at hl
  rw [green_function_iterate,pow_succ] at hl
  rw [height,greenM_eq_two_mul,div_lt_iff₀ (by positivity)]
  linarith

def energy (k : ℕ) := bandArea (height k)

lemma energy_nn (k : ℕ) : 0 ≤ energy k := MeasureTheory.measureReal_nonneg

def radial (t y : ℝ) : ℂ := ⟨t,y⟩

lemma radial_cost {q m : ℕ} (hm : q ≤ m) {t : ℝ} (ht : height m ≤ t)
    (ht' : t ≤ height q) (y : ℝ) :
    dist (extZ (radial t y)) (extZ (radial (height q) y)) ≤
      2 / Real.sqrt π * ∑ k ∈ Finset.Ico q m, Real.sqrt (energy k) := by
  induction m, hm using Nat.le_induction generalizing t with
  | base => simp [le_antisymm ht' ht]
  | succ m hqm ih =>
    rw [Finset.sum_Ico_succ_top hqm, mul_add]
    rcases le_total (height m) t with h|h
    · exact (ih h ht').trans (le_add_of_nonneg_right (by positivity))
    rw [height_succ] at ht
    apply (dist_triangle_left _ _ (extZ (radial (height m) y))).trans
    rw [add_comm, dist_comm (extZ (radial (height m) y)) (extZ (radial t y))]
    refine add_le_add (ih le_rfl (height_anti hqm)) ?_
    have he := dist_extZ_band (height_pos m) (height_le m)
      (u := radial t y) (v := radial (height m) y)
      ⟨ht,h⟩ ⟨by change height m / 2 ≤ height m; linarith [height_pos m],le_rfl⟩
    simp only [radial,sub_self,abs_zero,add_zero,abs_of_nonpos (sub_nonpos.mpr h)] at he
    have hp := height_pos m
    refine he.trans ((mul_le_mul_of_nonneg_left (show -(t-height m) ≤ height m/2 by linarith)
      (by positivity : 0 ≤ 4 * Real.sqrt (bandArea (height m)) / (Real.sqrt π * height m))).trans_eq ?_)
    unfold energy
    field_simp
    ring

def blockCost (q m : ℕ) := bandConstant (4*π) *
  ∑ k ∈ Finset.Icc q m, Real.sqrt (energy k)

lemma blockCost_nn (q m : ℕ) : 0 ≤ blockCost q m := by
  unfold blockCost bandConstant
  positivity

lemma pair_cost {q m : ℕ} (hm : q ≤ m) {u v : ℂ}
    (hu : height m ≤ u.re ∧ u.re ≤ height q)
    (hv : height m ≤ v.re ∧ v.re ≤ height q)
    {a : ℝ} (ha : |u.im-a| ≤ 4*π*height q) (hb : |v.im-a| ≤ 4*π*height q) :
    dist (extZ u) (extZ v) ≤ blockCost q m := by
  let f := fun k => Real.sqrt (energy k)
  let S := ∑ k ∈ Finset.Icc q m, f k
  have hp := height_pos q
  have hh : height q/2 ≤ height q := by linarith
  let U := radial (height q) u.im
  let V := radial (height q) v.im
  have hd := dist_extZ_band hp (height_le q) (u := U) (v := V) ⟨hh,le_rfl⟩ ⟨hh,le_rfl⟩
  have hsub : |u.im-v.im| ≤ 8*π*height q := by
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp ha,abs_le.mp hb]
  have hcap : dist (extZ U) (extZ V) ≤ 32*π/Real.sqrt π * S := by
    refine hd.trans ?_
    simp only [U,V,radial,sub_self,abs_zero,zero_add]
    refine (mul_le_mul_of_nonneg_left hsub (by positivity :
      0 ≤ 4 * Real.sqrt (bandArea (height q)) / (Real.sqrt π * height q))).trans ?_
    have he : f q ≤ S := Finset.single_le_sum (f := f) (fun _ _ => Real.sqrt_nonneg _)
      (Finset.mem_Icc.mpr ⟨le_rfl,hm⟩)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ 32*π/Real.sqrt π))
    unfold f energy
    field_simp
    ring
  have hs : ∑ k ∈ Finset.Ico q m, f k ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (fun _ _ _ => Real.sqrt_nonneg _)
  have hr := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 / Real.sqrt π)
  have hu' : dist (extZ u) (extZ U) ≤ 2/Real.sqrt π * S :=
    (radial_cost hm hu.1 hu.2 u.im).trans hr
  have hv' : dist (extZ v) (extZ V) ≤ 2/Real.sqrt π * S :=
    (radial_cost hm hv.1 hv.2 v.im).trans hr
  apply (dist_triangle _ (extZ U) _).trans
  refine (add_le_add hu' ((dist_triangle _ (extZ V) _).trans
    (add_le_add hcap ((dist_comm _ _).le.trans hv')))).trans_eq ?_
  change _ = 4*(1+2*(4*π))/Real.sqrt π * S
  ring

/-- Only the angular and height restrictions in the open exterior are used. -/
def TwoArcs (U : Set ℂ) (q : ℕ) : Prop :=
  ∃ a b : ℝ, ∀ x ∈ U, x ∉ MandelbrotSet →
    ∃ w : ℂ, extZ w = x ∧ 0 < w.re ∧ w.re ≤ height q ∧
      (|w.im-a| ≤ 4*π*height q ∨ |w.im-b| ≤ 4*π*height q)

theorem sepThree_sq_le {q m : ℕ} (hm : q ≤ m) {U : Set ℂ} (ha : TwoArcs U q) :
    sepThree (escaping U m)^2 ≤ bandConstant (4*π)^2 * ((Finset.Icc q m).card : ℝ) *
      ∑ k ∈ Finset.Icc q m, energy k := by
  obtain ⟨a,b,ha⟩ := ha
  have lift (x : ℂ) (hx : x ∈ escaping U m) :
      ∃ w : ℂ, extZ w = x ∧ (height m ≤ w.re ∧ w.re ≤ height q) ∧
        (|w.im-a| ≤ 4*π*height q ∨ |w.im-b| ≤ 4*π*height q) := by
    have hg := height_lt_green_of_escape hx.2
    obtain ⟨w,rfl,hw,hw',hab⟩ := ha x hx.1 (fun h => by
      rw [greenM_eq_zero_iff.mpr h] at hg; linarith [height_pos m])
    rw [greenM_extZ hw] at hg
    exact ⟨w,rfl,⟨hg.le,hw'⟩,hab⟩
  have hle : sepThree (escaping U m) ≤ blockCost q m := by
    apply Real.sSup_le _ (blockCost_nn q m)
    rintro _ ⟨x,hx,y,hy,z,hz,rfl⟩
    obtain ⟨u,rfl,hu,cu⟩ := lift x hx
    obtain ⟨v,rfl,hv,cv⟩ := lift y hy
    obtain ⟨w,rfl,hw,cw⟩ := lift z hz
    rcases cu with cu|cu <;> rcases cv with cv|cv
    · exact min_le_of_left_le (pair_cost hm hu hv cu cv)
    · rcases cw with cw|cw
      · exact min_le_of_right_le (min_le_of_left_le (pair_cost hm hu hw cu cw))
      · exact min_le_of_right_le (min_le_of_right_le (pair_cost hm hv hw cv cw))
    · rcases cw with cw|cw
      · exact min_le_of_right_le (min_le_of_right_le (pair_cost hm hv hw cv cw))
      · exact min_le_of_right_le (min_le_of_left_le (pair_cost hm hu hw cu cw))
    · exact min_le_of_left_le (pair_cost hm hu hv cu cv)
  apply (pow_le_pow_left₀ (three_nn _) hle 2).trans
  rw [blockCost,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he := sq_sum_le_card_mul_sum_sq (s := Finset.Icc q m) (f := fun k => Real.sqrt (energy k))
  simpa only [Real.sq_sqrt (energy_nn _)] using he

end
end MLC.Necklace

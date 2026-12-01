import Mlc.Research.Wave.WG2Cap
import Mlc.Research.Wave.WG2Doubling
import Mlc.Research.Wave.WG2Closure
import Mlc.Research.Wave.WG2Growth
/-!
# Edges: the statements of the assigned leaves and how their children imply them

The assigned leaves G.1.1, G.1.2, G.1.3 and G.3.2.1 of the problem tree are closed by their children.
This module states each leaf as a proposition (`G11Statement`, `G12Statement`, `G13Statement`,
`G321Statement`) and proves it from the Lean theorems of the children (the edge theorems
`g11_of_children`, …). It also states the approximability hypothesis (A) of the closure by a
cluster point in terms of bounded-type members (`approximable_of_boundedType`), and the quadratic
growth condition of Cheraghi–Shishikura in the case `m_i = 1` (`QuadraticGrowth`).

Nothing here adds mathematics beyond the packaging of the children; the statements are the ones of
the nodes of the tree.
-/

namespace MLC.Research.WG2

open Set Filter Topology

noncomputable section

/-- **G.1.1.** The cap is pointwise, it is the one-step contraction with a positive factor above a
ceiling, and it gives the exponential growth bound for every tower. -/
def G11Statement : Prop :=
  (∀ (T : WidthTower) (C₀ B₀ : ℝ), T.JumpCap C₀ B₀ ↔
      ∀ m, T.width (m + 1) < C₀ * T.width m ∨ T.width (m + 1) ≤ B₀) ∧
    (∀ T : WidthTower, (∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀) ↔
      ∃ Δ B : ℝ, 0 < Δ ∧ CeilingContraction T Δ B) ∧
    (∀ (T : WidthTower) (C₀ B₀ : ℝ), 0 < C₀ → T.JumpCap C₀ B₀ → T.ExpGrowth)

/-- The edge of G.1.1: its children give it. -/
theorem g11_of_children : G11Statement :=
  ⟨jumpCap_iff_forall, exists_jumpCap_iff_exists_ceilingContraction,
    fun T _ _ hC h => expGrowth_of_jumpCap T hC h⟩

/-- **G.1.2.** A priori bounds are equivalent to the linear dichotomy with a cap, and with the cap
at the large periods for towers of unbounded relative periods; the two statements are independent. -/
def G12Statement : Prop :=
  (∀ T : WidthTower, T.APrioriBounds ↔
      T.LinearDichotomy ∧ ∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀) ∧
    (∀ T : WidthTower, (∀ P : ℕ, ∃ k, P < T.rel k) → (T.APrioriBounds ↔
      T.LinearDichotomy ∧ ∃ (P₀ : ℕ) (C₀ B₀ : ℝ), T.LargePeriodJumpCap P₀ C₀ B₀)) ∧
    (∃ T : WidthTower, (∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀) ∧ ¬ T.LinearDichotomy) ∧
    (∃ T : WidthTower, T.LinearDichotomy ∧ ¬ ∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀)

/-- The edge of G.1.2. -/
theorem g12_of_children : G12Statement :=
  ⟨aPrioriBounds_iff_linearDichotomy_and_jumpCap,
    aPrioriBounds_iff_linearDichotomy_and_largePeriodJumpCap, jumpCap_not_imp_linearDichotomy,
    linearDichotomy_not_imp_jumpCap⟩

/-- **G.1.3.** The factorial tower has a cap with the period-dependent ceiling `p!`, and a ceiling
that depends on the period suffices exactly when it is bounded. -/
def G13Statement : Prop :=
  (∀ C₀ : ℝ, PeriodCap WidthTower.factTower C₀ (fun p => (p.factorial : ℝ))) ∧
    ¬ WidthTower.factTower.APrioriBounds ∧
    ∀ B : ℕ → ℝ, (∀ T : WidthTower, T.Teichmuller → T.LinearDichotomy →
        (∀ m, T.width (m + 1) ≤ B (T.rel m)) → T.APrioriBounds) ↔ ∃ B₀ : ℝ, ∀ p, B p ≤ B₀

/-- The edge of G.1.3. -/
theorem g13_of_children : G13Statement :=
  ⟨factTower_periodCap, WidthTower.factTower_not_bounded, periodCap_suffices_iff⟩

/-- **G.3.2.1.** The deep-doubling lemma and its uniform version. -/
def G321Statement : Prop :=
  (∀ (w : ℕ → ℝ) (K : ℝ), 0 < K → (∃ B, ∀ n, w n ≤ B) → ForwardDoubling w K → ∀ m, w m < K) ∧
    ∀ {ι : Type} (w : ι → ℕ → ℝ) (K : ℝ), 0 < K → (∀ i, ∃ B, ∀ n, w i n ≤ B) →
      (∀ i, ForwardDoubling (w i) K) → ∀ i m, w i m < K

/-- The edge of G.3.2.1. -/
theorem g321_of_children : G321Statement :=
  ⟨fun _ _ hK hb hd => lt_of_forwardDoubling hK hb hd,
    fun w _ hK hb hd => family_lt_of_forwardDoubling w hK hb hd⟩

/-- The approximability hypothesis (A) of the closure by a cluster point from three facts about a
class `BT` of bounded-type members: every prefix class contains one, each has qualitative a priori
bounds, and each has the forward doubling at the absolute threshold `K`. -/
theorem approximable_of_boundedType {X : Type*} [TopologicalSpace X] (S : PrefixSystem X)
    (BT : X → Prop) {K : ℝ} (hex : ∀ x n, ∃ y, S.same n x y ∧ BT y)
    (hfin : ∀ y, BT y → (S.tow y).APrioriBounds)
    (hdbl : ∀ y, BT y → ForwardDoubling (S.tow y).width K) : S.Approximable K := fun x n => by
  obtain ⟨y, hy, hby⟩ := hex x n
  exact ⟨y, hy, hfin y hby, hdbl y hby⟩

/-- **The approximability hypothesis in the form of the neutral proof** (Dudko–Lyubich,
arXiv:2210.09280, Theorem 10.1): every prefix class contains a member of a class `BT` that has
qualitative a priori bounds, the forward doubling at the absolute threshold `K` above a level `N`
that depends on the member (the golden-mean tail), and the persistence of a violation of `K` below
`N` (the induction from deep to shallow levels through the prefix). Then (A') holds. -/
theorem boundedApproximants_of_tail_persistence {X : Type*} [TopologicalSpace X]
    (S : PrefixSystem X) (BT : X → Prop) {K : ℝ} (hK : 0 < K)
    (hex : ∀ x n, ∃ y, S.same n x y ∧ BT y) (hfin : ∀ y, BT y → (S.tow y).APrioriBounds)
    (htail : ∀ y, BT y → ∃ N : ℕ,
      (∀ m, N ≤ m → K ≤ (S.tow y).width m →
        ∃ n, m < n ∧ 2 * (S.tow y).width m ≤ (S.tow y).width n) ∧
      ∀ m, m < N → K ≤ (S.tow y).width m → ∃ n, m < n ∧ K ≤ (S.tow y).width n) :
    S.BoundedApproximants K := fun x n => by
  obtain ⟨y, hy, hby⟩ := hex x n
  obtain ⟨N, hd, hp⟩ := htail y hby
  exact ⟨y, hy, lt_of_tail_doubling_persistence hK N (hfin y hby) hd hp⟩

/-- The quadratic growth condition of Cheraghi–Shishikura (arXiv:1509.07843, equation (44)) in the
case `m_i = 1`: `q_1 ≥ N` and `q_{i+1} ≥ q_i²`. -/
def QuadraticGrowth (N : ℝ) (q : ℕ → ℝ) : Prop :=
  N ≤ q 1 ∧ ∀ i, 1 ≤ i → q i ^ 2 ≤ q (i + 1)

/-- Under the quadratic growth condition with `N ≥ 2` the loss of the Pommerenke–Levin–Yoccoz
inequality is at most `1 / N` at every level. -/
theorem plyLoss_le_of_quadraticGrowth' {N : ℝ} (hN : 2 ≤ N) {q : ℕ → ℝ}
    (hq : QuadraticGrowth N q) : ∀ i, 1 ≤ i → plyLoss q i ≤ 1 / N := fun i hi => by
  have h1 : 2 ≤ q 1 := hN.trans hq.1
  have := plyLoss_le_of_quadraticGrowth q h1 hq.2 i hi
  have hN0 : 0 < N := by linarith
  have : 1 / q 1 ≤ 1 / N := one_div_le_one_div_of_le hN0 hq.1
  linarith [plyLoss_le_of_quadraticGrowth q h1 hq.2 i hi]

end

end MLC.Research.WG2

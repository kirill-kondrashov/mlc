import Mlc.Research.RenormalizationExample
import Mlc.Research.Wave.WDYGeometry

/-!
# Infinite towers of renormalizations

A *tower of renormalizations* of `c` (`RenormalizationTower c`) is an infinite sequence of quadratic-like maps `g₀ = f_c, g₁, g₂, …` with `0` in all the filled
Julia sets, such that `g_{k+1}` is a restriction of an iterate `g_k^r` with `r ≥ 2`, and the first `r` points of the orbits of `g_{k+1}` stay in the domain of `g_k`.
This is an infinite `RenormalizationChain` without the condition that each step is the *first* renormalization.

* **`nonempty_tower_of_not_raySeparable`**: let `c ∈ M` be a limit of parameters off `M`, with all cycles repelling, and let the critical orbit not fall on a
  cycle. If `c` is not ray-separable, it has a tower of renormalizations.
* **`nonempty_parameterRealization_of_isEmpty_tower`**: so Lemma T holds at every `c ∈ M` that has no tower of renormalizations.
* `RenormalizationTower.exists_renormPeriod`: a tower gives renormalization periods `≥ 2^k` for all `k`. So this theorem contains
  `nonempty_parameterRealization_of_renormPeriods_le`.
* `isEmpty_tower_of_falls`: a parameter with a finite critical orbit has no tower.
* `nonempty_tower_of_infinitelyRenormalizable`: a parameter that is `InfinitelyRenormalizable` (an infinite chain of first renormalizations) has a tower, so its
  renormalization periods are not bounded. The converse is not proved: it needs that the first renormalization of a level that has a renormalization can be
  renormalized again.

The proof of the first theorem. Suppose that a level `g`, a restriction of `f^q`, contains the closures of the critical pieces of a graph `G`. Add to `G` finitely many
rays that separate `0` from `f^j(0)`, `1 ≤ j ≤ q`. As `c` is not ray-separable, the new graph has a period `q' > q`, and `q` divides `q'`, as the new pieces are
smaller. The thickening of a new critical piece of a large depth (`exists_thickening_in`) is the next level.

By hand; the proof has no independent reader.
-/

open Complex Filter Topology Set Metric
open MLC.Research.WDY

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-! ## Towers -/

/-- **An infinite tower of renormalizations** of `f_c`: the data of an infinite `RenormalizationChain` without its field `first`. -/
structure RenormalizationTower (c : ℂ) where
  level : ℕ → QuadraticLike
  rel : ℕ → ℕ
  level_zero_eq : ∀ z ∈ (level 0).dom, (level 0).toFun z = fc c z
  filled_zero : (level 0).filled = K c
  zero_mem_filled : ∀ k, (0 : ℂ) ∈ (level k).filled
  two_le_rel : ∀ k, 2 ≤ rel k
  step : ∀ k, IsIterateRestriction (level k) (rel k) (level (k + 1))

/-- The iterates of a restriction of `f^q`, along an orbit in its domain. -/
lemma iterate_eq_of_mem {g : QuadraticLike} {q : ℕ} (hg : ∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z) {z : ℂ} :
    ∀ r, (∀ j < r, g.toFun^[j] z ∈ g.dom) → g.toFun^[r] z = (fc c)^[q * r] z := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro h
    rw [Function.iterate_succ_apply', hg _ (h r (Nat.lt_succ_self r)), ih fun j hj => h j (Nat.lt_succ_of_lt hj), ← Function.iterate_add_apply]
    congr 1; ring

/-- **A tower has arbitrarily large renormalization periods.** -/
theorem RenormalizationTower.exists_renormPeriod (T : RenormalizationTower c) (k : ℕ) : ∃ q, 2 ^ k ≤ q ∧ RenormPeriod c q := by
  suffices h : ∃ q, 2 ^ k ≤ q ∧ ∀ z ∈ (T.level k).dom, (T.level k).toFun z = (fc c)^[q] z by
    obtain ⟨q, h1, h2⟩ := h
    exact ⟨q, h1, Nat.one_le_two_pow.trans h1, T.level k, h2, T.zero_mem_filled k⟩
  induction k with
  | zero => exact ⟨1, by simp, fun z hz => by rw [Function.iterate_one]; exact T.level_zero_eq z hz⟩
  | succ k ih =>
    obtain ⟨q, h1, h2⟩ := ih
    refine ⟨q * T.rel k, ?_, fun z hz => ?_⟩
    · rw [pow_succ]; exact Nat.mul_le_mul h1 (T.two_le_rel k)
    · rw [(T.step k).eq_iterate z hz]
      exact iterate_eq_of_mem h2 _ ((T.step k).orbit_mem z hz)

/-- **An infinite chain of first renormalizations is a tower.** -/
theorem nonempty_tower_of_infinitelyRenormalizable (h : InfinitelyRenormalizable c) : Nonempty (RenormalizationTower c) := by
  obtain ⟨C, hC⟩ := h
  have hle : ∀ k : ℕ, (k : ℕ∞) ≤ C.len := fun k => by rw [hC]; exact le_top
  have hlt : ∀ k : ℕ, (k : ℕ∞) < C.len := fun k => by rw [hC]; exact ENat.natCast_lt_top k
  exact ⟨⟨C.level, C.rel, C.level_zero_eq, C.filled_zero, fun k => C.zero_mem_filled k (hle k), fun k => C.two_le_rel k (hlt k), fun k => C.step k (hlt k)⟩⟩

/-- **The renormalization periods of an infinitely renormalizable parameter are not bounded.** -/
theorem exists_renormPeriod_of_infinitelyRenormalizable (h : InfinitelyRenormalizable c) (D : ℕ) : ∃ q, D < q ∧ RenormPeriod c q := by
  obtain ⟨T⟩ := nonempty_tower_of_infinitelyRenormalizable h
  obtain ⟨q, h1, h2⟩ := T.exists_renormPeriod D
  exact ⟨q, D.lt_two_pow_self.trans_le h1, h2⟩

/-! ## Graphs of rays -/

/-- A finite graph of periodic rays, at least two at every landing point. -/
structure RayGraph (c : ℂ) where
  n : ℕ
  σ : Fin n → Fin n
  θ : Fin n → ℝ
  A : Fin n → ℂ
  p : ℕ
  hn : 1 ≤ n
  hp : 1 ≤ p
  hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k
  hper : ∀ i, σ^[p] i = i
  hl : ∀ i, Lands c (θ i) (A i)
  htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k

namespace RayGraph

/-- The pieces of the puzzle of the graph, from the potential `1` on. -/
def piece (G : RayGraph c) (N : ℕ) (z : ℂ) : Set ℂ := famPiece (sysGraph G.σ G.θ) 1 N c z

variable (hc : c ∈ MandelbrotSet) (hrep : ∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖)
include hc hrep

lemma repelling (G : RayGraph c) (i : Fin G.n) : 1 < ‖deriv ((fc c)^[G.p]) (G.A i)‖ :=
  hrep _ G.hp _ (by rw [iterate_land_of_lands hc G.hθ G.hl, G.hper])

lemma system (G : RayGraph c) : RaySystem c G.σ G.θ (fun i s => dynRay c (G.θ i) s) G.A := exists_raySystem hc G.hθ G.hl G.hp (G.repelling hc hrep)

/-- **The union of two graphs.** -/
theorem exists_union (G H : RayGraph c) : ∃ U : RayGraph c, ∀ N z, U.piece N z ⊆ G.piece N z ∧ U.piece N z ⊆ H.piece N z := by
  classical
  let e : Fin G.n ⊕ Fin H.n ≃ Fin (G.n + H.n) := finSumFinEquiv
  let σ₀ : Fin G.n ⊕ Fin H.n → Fin G.n ⊕ Fin H.n := Sum.map G.σ H.σ
  let θ₀ : Fin G.n ⊕ Fin H.n → ℝ := Sum.elim G.θ H.θ
  let A₀ : Fin G.n ⊕ Fin H.n → ℂ := Sum.elim G.A H.A
  have h₁ : ∀ m i, σ₀^[m] (Sum.inl i) = Sum.inl (G.σ^[m] i) := fun m i => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  have h₂ : ∀ m i, σ₀^[m] (Sum.inr i) = Sum.inr (H.σ^[m] i) := fun m i => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  have hσ : ∀ m i, (e ∘ σ₀ ∘ e.symm)^[m] i = e (σ₀^[m] (e.symm i)) := fun m i => by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; simp
  let U : RayGraph c :=
    { n := G.n + H.n
      σ := e ∘ σ₀ ∘ e.symm
      θ := θ₀ ∘ e.symm
      A := A₀ ∘ e.symm
      p := G.p * H.p
      hn := G.hn.trans (Nat.le_add_right _ _)
      hp := Nat.mul_pos G.hp H.hp
      hθ := fun i => by
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        rcases e.symm i with j | j
        · exact G.hθ j
        · exact H.hθ j
      hper := fun i => by
        rw [hσ]
        obtain ⟨j, rfl⟩ := e.surjective i
        rw [Equiv.symm_apply_apply]
        rcases j with j | j
        · rw [h₁, Function.iterate_mul, Function.iterate_fixed (G.hper j)]
        · rw [h₂, mul_comm, Function.iterate_mul, Function.iterate_fixed (H.hper j)]
      hl := fun i => by
        simp only [Function.comp_apply]
        rcases e.symm i with j | j
        · exact G.hl j
        · exact H.hl j
      htwo := fun i => by
        obtain ⟨j, rfl⟩ := e.surjective i
        rcases j with j | j
        · obtain ⟨l, h1, h2⟩ := G.htwo j
          exact ⟨e (Sum.inl l), by simpa [A₀] using h1, by simpa [θ₀] using h2⟩
        · obtain ⟨l, h1, h2⟩ := H.htwo j
          exact ⟨e (Sum.inr l), by simpa [A₀] using h1, by simpa [θ₀] using h2⟩ }
  have hUs := U.system hc hrep
  -- the graphs are parts of the union
  have hsub : ∀ (X : RayGraph c) (ι : Fin X.n → Fin U.n), (∀ i, U.θ (ι i) = X.θ i) → (∀ i, U.A (ι i) = X.A i) → sysGraph X.σ X.θ c ⊆ sysGraph U.σ U.θ c := by
    intro X ι h1 h2 z hz
    rw [(X.system hc hrep).graph_eq] at hz
    rw [hUs.graph_eq]
    obtain ⟨i, rfl | ⟨s, hs, rfl⟩⟩ := hz
    · exact ⟨ι i, Or.inl (h2 i).symm⟩
    · exact ⟨ι i, Or.inr ⟨s, hs, by simp only [h1]⟩⟩
  have hmono : ∀ (X : RayGraph c), sysGraph X.σ X.θ c ⊆ sysGraph U.σ U.θ c → ∀ N z, U.piece N z ⊆ X.piece N z := fun X hX N z =>
    connectedComponentIn_mono z fun w hw => ⟨hw.1, fun h => hw.2 (hX h)⟩
  exact ⟨U, fun N z => ⟨hmono G (hsub G (fun i => e (Sum.inl i)) (fun i => by simp [U, θ₀]) fun i => by simp [U, A₀]) N z,
    hmono H (hsub H (fun i => e (Sum.inr i)) (fun i => by simp [U, θ₀]) fun i => by simp [U, A₀]) N z⟩⟩

omit hrep in
/-- **A graph that separates `0` from the first points of its orbit.** -/
theorem exists_separating (hrep : ∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖) (hcl : c ∈ closure (MandelbrotSet : Set ℂ)ᶜ) (h0 : Reg c 0)
    (D : ℕ) : ∃ H : RayGraph c, ∀ j, 1 ≤ j → j ≤ D → ∃ N, (fc c)^[j] 0 ∉ H.piece N 0 := by
  choose a b v R h1 h2 using fun m : Fin (D + 1) => exists_pair_of_critical hc hcl h0 hrep (d := (m : ℕ) + 1) (by omega)
  obtain ⟨K, n, σ, θ, A, P, hn, hP, hθ, hper, hl, htwo, hK⟩ := exists_graph_of_pairs hc h0 (by omega) R
  let H : RayGraph c := ⟨n, σ, θ, A, P, hn, hP, hθ, hper, hl, htwo⟩
  refine ⟨H, fun j hj hjD => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact ⟨K, not_mem_famPiece_of_pair hc (H.system hc hrep) (R ⟨i, by omega⟩) (hK _).1 (hK _).2 (h1 _) (h2 ⟨i, by omega⟩)⟩

end RayGraph

/-! ## The next level -/

/-- **The return times of the critical pieces are the multiples of the least one.** -/
lemma dvd_of_return (B : PuzzleBase c) {q : ℕ} (hq : 1 ≤ q) (hall : ∀ N, (fc c)^[q] 0 ∈ B.piece N 0)
    (hmin : ∀ j, 1 ≤ j → j < q → ∃ N, (fc c)^[j] 0 ∉ B.piece N 0) : (∀ i N, (fc c)^[q * i] 0 ∈ B.piece N 0) ∧ ∀ j, (∀ N, (fc c)^[j] 0 ∈ B.piece N 0) → q ∣ j := by
  have h0 : ∀ N, (0 : ℂ) ∈ B.domain N := fun N => connectedComponentIn_nonempty_iff.1 ⟨_, hall N⟩
  have hret : ∀ i N, (fc c)^[q * i] 0 ∈ B.piece N 0 := fun i => by
    induction i with
    | zero => exact fun N => B.mem_piece_self (h0 N)
    | succ i ih =>
      intro N
      have h1 := mem_image_of_mem ((fc c)^[q]) (ih (N + q))
      rw [B.image_piece_iterate_le (Nat.le_add_left q N) (h0 _), Nat.add_sub_cancel, B.piece_eq_of_mem (hall N), ← Function.iterate_add_apply] at h1
      rwa [Nat.mul_succ, add_comm]
  refine ⟨hret, fun j hj => ?_⟩
  by_contra hdvd
  have hr : 1 ≤ j % q := Nat.pos_of_ne_zero fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨N, hN⟩ := hmin (j % q) hr (Nat.mod_lt _ hq)
  refine hN ?_
  -- `f^j(0)` is in the piece of `f^{j % q}(0)`
  have h1 := mem_image_of_mem ((fc c)^[j % q]) (hret (j / q) (N + j % q))
  rw [B.image_piece_iterate_le (Nat.le_add_left _ N) (h0 _), Nat.add_sub_cancel, ← Function.iterate_add_apply, Nat.mod_add_div] at h1
  rw [← B.piece_eq_of_mem (hj N), B.piece_eq_of_mem h1]
  exact B.mem_piece_self (PuzzleBase.iterate_mem_domain (h0 _))

/-- The level `g` of a tower, a restriction of `f^q`, contains the closures of the critical pieces of `G`. -/
structure LevelOf (G : RayGraph c) (q : ℕ) (g : QuadraticLike) : Prop where
  pos : 1 ≤ q
  dvd : ∀ j, (∀ N, (fc c)^[j] 0 ∈ G.piece N 0) → q ∣ j
  dom : ∃ N, ∀ m, N ≤ m → ∀ i, closure (G.piece m ((fc c)^[q * i] 0)) ⊆ g.dom
  map : ∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z
  zero : (0 : ℂ) ∈ g.filled

section Next

variable (hc : c ∈ MandelbrotSet) (hcl : c ∈ closure (MandelbrotSet : Set ℂ)ᶜ) (h0 : Reg c 0)
  (hrep : ∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖) (hns : ¬ RaySeparable c)
include hc hcl h0 hrep hns

/-- **The next level.** -/
theorem LevelOf.exists_next {G : RayGraph c} {q : ℕ} {g : QuadraticLike} (L : LevelOf G q g) :
    ∃ (G' : RayGraph c) (q' r : ℕ) (g' : QuadraticLike), LevelOf G' q' g' ∧ 2 ≤ r ∧ IsIterateRestriction g r g' := by
  classical
  obtain ⟨H, hH⟩ := RayGraph.exists_separating hc hrep hcl h0 q
  obtain ⟨U, hU⟩ := G.exists_union hc hrep H
  -- the period of the union
  have hcon : ∃ j, 1 ≤ j ∧ ∀ N, (fc c)^[j] 0 ∈ U.piece N 0 := by
    by_contra hno
    push Not at hno
    exact hns ⟨U.n, U.σ, U.θ, U.A, U.p, 1, U.hn, U.hp, one_pos, U.hθ, U.hper, U.hl, U.htwo, hno⟩
  obtain ⟨q', ⟨hq', hall⟩, hmin'⟩ : ∃ q, (1 ≤ q ∧ ∀ N, (fc c)^[q] 0 ∈ U.piece N 0) ∧ ∀ j, j < q → ¬ (1 ≤ j ∧ ∀ N, (fc c)^[j] 0 ∈ U.piece N 0) :=
    ⟨Nat.find hcon, Nat.find_spec hcon, fun j hj => Nat.find_min hcon hj⟩
  have hmin : ∀ j, 1 ≤ j → j < q' → ∃ N, (fc c)^[j] 0 ∉ U.piece N 0 := fun j h1 h2 => by
    by_contra h
    push Not at h
    exact hmin' j h2 ⟨h1, h⟩
  have hqq' : q < q' := by
    by_contra h
    obtain ⟨N, hN⟩ := hH q' hq' (not_lt.1 h)
    exact hN ((hU N 0).2 (hall N))
  obtain ⟨r, rfl⟩ := L.dvd q' fun N => (hU N 0).1 (hall N)
  have hr : 2 ≤ r := by
    by_contra h
    have : r ≤ 1 := by omega
    have := Nat.mul_le_mul_left q this
    omega
  set B := (U.system hc hrep).base one_pos with hB
  have hallB : ∀ N, (fc c)^[q * r] 0 ∈ B.piece N 0 := hall
  have h0D : ∀ N, (0 : ℂ) ∈ B.domain N := fun N => connectedComponentIn_nonempty_iff.1 ⟨_, hallB N⟩
  obtain ⟨hret, hdvd⟩ := dvd_of_return B hq' hallB hmin
  obtain ⟨N, hN⟩ := L.dom
  obtain ⟨n, hn, hth⟩ := exists_thickening_in hc hq' U.hn U.hp one_pos U.hθ U.hper U.hl (U.repelling hc hrep) U.htwo hall hmin (N + q * r)
  -- the points whose first orbit is in the domain of `g`
  set O : Set ℂ := ⋂ j ∈ Finset.range r, (fc c)^[q * j] ⁻¹' g.dom with hO
  have hOo : IsOpen O := isOpen_biInter_finset fun j _ => g.isOpen_dom.preimage (continuous_iterate_fc c _)
  have hQO : closure (B.piece n 0) ⊆ O := by
    intro z hz
    refine mem_iInter₂.2 fun j hj => ?_
    have hjr : q * j < q * r := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) L.pos
    have h1 : (fc c)^[q * j] z ∈ closure ((fc c)^[q * j] '' B.piece n 0) := image_closure_subset_closure_image (continuous_iterate_fc c _) ⟨z, hz, rfl⟩
    rw [B.image_piece_iterate_le (by omega) (h0D _)] at h1
    exact hN (n - q * j) (by omega) j (closure_mono (hU _ _).1 h1)
  obtain ⟨V, hVo, hVs, hVb, hVO, hVj, hcV, horb, hPU⟩ := hth O hOo hQO
  have h0V : (fc c)^[q * r] 0 ∈ V := hcV (subset_closure (by simpa using horb 1))
  obtain ⟨g', e1, -, e3⟩ := exists_quadraticLike hq' hVo hVs hVb hVj h0V hcV
  refine ⟨U, q * r, r, g', ⟨hq', hdvd, ⟨n + q * r, fun m hm i => ?_⟩, fun z _ => by rw [e3], ?_⟩, hr, ?_⟩
  · rw [e1]
    have h1 : B.piece m ((fc c)^[q * r * i] 0) = B.piece m 0 := B.piece_eq_of_mem (hret i m)
    show closure (B.piece m _) ⊆ _
    rw [h1]
    exact (closure_mono (B.piece_anti hm (h0D _))).trans hPU
  · refine g'.mem_filled_iff.2 fun k => ?_
    rw [e1, e3, ← Function.iterate_mul]
    exact horb k
  · have hmem : ∀ z ∈ g'.dom, ∀ j < r, (fc c)^[q * j] z ∈ g.dom := fun z hz j hj => by
      rw [e1] at hz
      exact mem_iInter₂.1 (hVO (hcV (subset_closure hz))) j (Finset.mem_range.2 hj)
    have horb' : ∀ z ∈ g'.dom, ∀ j ≤ r, g.toFun^[j] z = (fc c)^[q * j] z := fun z hz j => by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ih (by omega), L.map _ (hmem z hz j (by omega)), ← Function.iterate_add_apply]
        congr 1; ring
    exact ⟨fun z hz j hj => by rw [horb' z hz j hj.le]; exact hmem z hz j hj, fun z hz => by rw [e3, horb' z hz r le_rfl]⟩

/-- **A parameter that is not ray-separable has a tower of renormalizations**, if `c` is a limit of parameters off `M`, all cycles are repelling, and the critical
orbit does not fall on a cycle. -/
theorem nonempty_tower_of_not_raySeparable : Nonempty (RenormalizationTower c) := by
  classical
  -- the level `0`
  obtain ⟨G₀, -⟩ := RayGraph.exists_separating hc hrep hcl h0 1
  set M₀ := max (48 * (1 + ‖c‖)) (Real.exp 1 + 1) with hM₀
  set ρ := max (R c) (M₀ ^ 2 + ‖c‖) + 1 with hρ
  have hR : R c < ρ := by rw [hρ]; linarith [le_max_left (R c) (M₀ ^ 2 + ‖c‖)]
  have hR' : M₀ ^ 2 + ‖c‖ < ρ := by rw [hρ]; linarith [le_max_right (R c) (M₀ ^ 2 + ‖c‖)]
  have hdom₀ : ∀ m z, closure (G₀.piece m z) ⊆ (quadraticLike c ρ hR).dom := by
    intro m z w hw
    have h1 : green_function c w ≤ 1 := closure_minimal (t := {w | green_function c w ≤ 1}) (fun y hy => by
      have h2 := (mem_famDom_iff.1 (connectedComponentIn_subset {w | (c, w) ∈ famDom (sysGraph G₀.σ G₀.θ) 1 m} z hy)).1
      exact h2.le.trans (div_le_self zero_le_one (one_le_pow₀ one_le_two))) (isClosed_le (continuous_green_function c) continuous_const) hw
    have h3 : ‖w‖ ≤ M₀ := norm_le_of_green_le c h1
    show ‖w ^ 2 + c‖ < ρ
    calc ‖w ^ 2 + c‖ ≤ ‖w‖ ^ 2 + ‖c‖ := by rw [← norm_pow]; exact norm_add_le _ _
      _ ≤ M₀ ^ 2 + ‖c‖ := by gcongr
      _ < ρ := hR'
  have L₀ : LevelOf G₀ 1 (quadraticLike c ρ hR) := ⟨le_rfl, fun j _ => one_dvd j, ⟨0, fun m _ i => hdom₀ m _⟩, fun z _ => by simp, by
    rw [filled_quadraticLike]; exact zero_mem_K hc⟩
  -- the sequence
  let S := {x : RayGraph c × ℕ × QuadraticLike // LevelOf x.1 x.2.1 x.2.2}
  have hnext : ∀ x : S, ∃ (y : S) (r : ℕ), 2 ≤ r ∧ IsIterateRestriction x.1.2.2 r y.1.2.2 := fun x => by
    obtain ⟨G', q', r, g', h1, h2, h3⟩ := x.2.exists_next hc hcl h0 hrep hns
    exact ⟨⟨(G', q', g'), h1⟩, r, h2, h3⟩
  choose nxt rl hrl hst using hnext
  let sq : ℕ → S := fun k => nxt^[k] ⟨(G₀, 1, quadraticLike c ρ hR), L₀⟩
  have hsq : ∀ k, sq (k + 1) = nxt (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  exact ⟨⟨fun k => (sq k).1.2.2, fun k => rl (sq k), fun z _ => rfl, filled_quadraticLike hR, fun k => (sq k).2.zero, fun k => hrl _, fun k => by
    simp only [hsq]; exact hst (sq k)⟩⟩

end Next

/-- **Lemma T at every `c ∈ M` without an infinite tower of renormalizations**, with no other hypothesis. -/
theorem nonempty_parameterRealization_of_isEmpty_tower (hc : c ∈ MandelbrotSet) (hT : IsEmpty (RenormalizationTower c)) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  rcases parameterRealization_or_regular hc bud with h | ⟨hcl, hrep, h0⟩
  · exact h
  by_cases hs : RaySeparable c
  · exact nonempty_parameterRealization_of_raySeparable hc hs bud
  · exact (hT.false (nonempty_tower_of_not_raySeparable hc hcl h0 hrep hs).some).elim

/-- **A parameter with a finite critical orbit has no tower of renormalizations**, so the hypothesis of the last theorem is not empty. -/
theorem isEmpty_tower_of_falls {m n : ℕ} (hm : 1 ≤ m) (e : (fc c)^[m + n] 0 = (fc c)^[n] 0) : IsEmpty (RenormalizationTower c) :=
  ⟨fun T => by
    obtain ⟨q, h1, h2⟩ := T.exists_renormPeriod (m + n)
    exact absurd (renormPeriod_le_of_falls hm e h2) (not_le.2 ((m + n).lt_two_pow_self.trans_le h1))⟩

/-- **A parameter with bounded renormalization periods is not infinitely renormalizable.** -/
theorem not_infinitelyRenormalizable_of_renormPeriods_le {D : ℕ} (hD : ∀ q, RenormPeriod c q → q ≤ D) : ¬ InfinitelyRenormalizable c := fun h => by
  obtain ⟨q, h1, h2⟩ := exists_renormPeriod_of_infinitelyRenormalizable h D
  exact absurd (hD q h2) (not_le.2 h1)

end

end MLC.Quadratic

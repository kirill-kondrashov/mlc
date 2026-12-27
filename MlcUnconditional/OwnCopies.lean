import MlcUnconditional.RayDomain
import Mlc.Research.PuzzleThickening
import Mlc.Research.MissingPart
import Mlc.Research.CopyChains

/-!
# Small copies by rays, and the necklace statement without the external project

The copies of `M` in `Copies.lean` are taken from the external project. Here a copy is defined by rays, in the words of our own library: **nothing of the external project is imported.**

* `RayCopy c q`: a finite graph of rays with a domain `W` of parameters, for which `q` is the first time such that `f_c^q(0)` is in the critical piece of every depth. `RayCopy.carrier`: the parameters that are in the closure of the parameter piece of `c` at every depth. For a small copy of period `q` with the rays of its root
  this is the small copy.
* `exists_rayCopy`: every puzzle period of `c` has such a copy.
* `RayNecklace`: at every `c ∈ M` with puzzle periods without a bound, the diameters of the copies of period `q` tend to `0` for `q → ∞`.
* **`locallyConnectedSpace_of_rayNecklace`**: then `M` is locally connected. The converse is in `OwnConverse.lean`.

The proof: a parameter piece meets `M ∖ P` only through finitely many points (parameters whose critical orbit falls on a repelling cycle, and the finite set that bounds `W`), so the component of `c` in `M ∩ closure P` is a neighbourhood of `c` in `M`. If the copy is small, some piece is small.
-/

open Set Filter Topology Metric

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {q : ℕ}

/-- **A small copy of `M`, by rays.** -/
structure RayCopy (c : ℂ) (q : ℕ) where
  /-- the domain of the parameters -/
  W : Set ℂ
  /-- the finite set that bounds it in `M` -/
  Y : Set ℂ
  /-- the graph of rays -/
  Γ : ℂ → Set ℂ
  /-- the angles of its rays -/
  Θ : ℝ → Prop
  /-- the level of the potential -/
  ρ : ℝ
  /-- a common period of the points of the graph -/
  m : ℕ
  fam : InnerFamily W Γ Θ
  /-- the graph is a system of finitely many periodic rays, at least two at every landing point, and the domain is bounded by rays of the same period -/
  sys : ∃ (n : ℕ) (σ : Fin n → Fin n) (θ : Fin n → ℝ) (p : ℕ), 1 ≤ n ∧ 1 ≤ p ∧ Γ = sysGraph σ θ ∧ (∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) ∧ (∀ i, σ^[p] i = i) ∧
    RayConvex W p ∧ ∀ x ∈ W, ∃ E A, RaySystem x σ θ E A ∧ ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k
  one_le : 1 ≤ m
  rep : ∀ x ∈ W, x ∈ MandelbrotSet → ∀ z ∈ Γ x, green_function x z = 0 → (fc x)^[m] ((fc x)^[0] z) = (fc x)^[0] z ∧ 1 < ‖deriv ((fc x)^[m]) ((fc x)^[0] z)‖
  finite : Y.Finite
  bound : closure W ∩ MandelbrotSet ⊆ W ∪ Y
  out : ∃ y ∈ MandelbrotSet, y ∉ W
  /-- a parameter ray that meets `W` is in `W` -/
  rays : RayClosed W
  pos : 0 < ρ
  mem : c ∈ W
  dom : ∀ n, (c, c) ∈ famDom Γ ρ n
  ret : ∀ N, (fc c)^[q] 0 ∈ famPiece Γ ρ N c 0
  least : ∀ j, 1 ≤ j → j < q → ∃ N, (fc c)^[j] 0 ∉ famPiece Γ ρ N c 0

namespace RayCopy

/-- The set of the parameters of the copy. -/
def carrier (C : RayCopy c q) : Set ℂ := ⋂ n, closure (famParaPiece C.Γ C.ρ C.W n c)

lemma antitone (C : RayCopy c q) : Antitone fun n => closure (famParaPiece C.Γ C.ρ C.W n c) := fun _ _ hmn => closure_mono (C.fam.famParaPiece_anti C.pos hmn)

lemma isCompact (C : RayCopy c q) : IsCompact C.carrier := (C.fam.isCompact_closure_famParaPiece C.pos 0).of_isClosed_subset (isClosed_iInter fun _ => isClosed_closure) (iInter_subset _ 0)

lemma self_mem (C : RayCopy c q) : c ∈ C.carrier := mem_iInter.2 fun n => subset_closure (mem_connectedComponentIn ⟨C.mem, C.dom n⟩)

lemma isPreconnected (C : RayCopy c q) : IsPreconnected C.carrier :=
  isPreconnected_iInter_antitone C.antitone (C.fam.isCompact_closure_famParaPiece C.pos) fun _ => isPreconnected_connectedComponentIn.closure

lemma subset_mandelbrot (C : RayCopy c q) : C.carrier ⊆ MandelbrotSet := InnerFamily.iInter_subset_mandelbrot

/-- **A small copy gives a small connected neighbourhood in `M`.** -/
theorem exists_nhd (C : RayCopy c q) (hc : c ∈ MandelbrotSet) {ε : ℝ} (h : C.carrier ⊆ ball c ε) :
    ∃ X ⊆ MandelbrotSet, c ∈ X ∧ IsPreconnected X ∧ X ⊆ ball c ε ∧ ∃ O, IsOpen O ∧ c ∈ O ∧ O ∩ MandelbrotSet ⊆ X := by
  obtain ⟨y, hyM, hyW⟩ := C.out
  obtain ⟨n, hn⟩ : ∃ n, closure (famParaPiece C.Γ C.ρ C.W n c) ⊆ ball c ε :=
    exists_subset_nhds_of_isCompact C.antitone.directed_ge (C.fam.isCompact_closure_famParaPiece C.pos) (isOpen_ball.mem_nhdsSet.2 h)
  set P := famParaPiece C.Γ C.ρ C.W n c with hP
  have hPo : IsOpen P := C.fam.isOpen_famParaPiece n
  have hPW : P ⊆ C.W := fun x hx => (connectedComponentIn_subset _ _ hx).1
  have hcP : c ∈ P := mem_connectedComponentIn ⟨C.mem, C.dom n⟩
  set L := MandelbrotSet ∩ closure P with hL
  have hLc : IsClosed L := isClosed_mandelbrot.inter isClosed_closure
  set X := connectedComponentIn L c with hX
  have hcL : c ∈ L := ⟨hc, subset_closure hcP⟩
  have hXL : X ⊆ L := connectedComponentIn_subset _ _
  -- finitely many points on the frontier
  set T : Set ℂ := L ∩ frontier P with hT
  have hTf : T.Finite := ((finite_tailP (n + 0) C.one_le).union C.finite).subset fun x hx => by
    rcases C.bound ⟨closure_mono hPW hx.1.2, hx.1.1⟩ with hxW | hxY
    · exact .inl (C.fam.falls_of_frontier C.rep C.pos hx.1.1 hxW hx.2).1
    · exact .inr hxY
  -- every component meets the frontier
  have hmeet : ∀ z ∈ L, ∃ t ∈ T, t ∈ connectedComponentIn L z := fun z hz => by
    by_contra hno
    push Not at hno
    have h1 := subset_of_component_disjoint_frontier isCompact_mandelbrot isConnected_mandelbrot_set.isPreconnected hPo hz
      (disjoint_left.2 fun w hw hwf => hno w ⟨connectedComponentIn_subset _ _ hw, hwf⟩ hw)
    exact hyW (hPW (h1 hyM))
  refine ⟨X, fun x hx => (hXL hx).1, mem_connectedComponentIn hcL, isPreconnected_connectedComponentIn, fun x hx => hn (hXL hx).2, ?_⟩
  set R : Set ℂ := ⋃ t ∈ T \ X, connectedComponentIn L t with hR
  have hRc : IsClosed R := (hTf.sdiff).isClosed_biUnion fun t _ => isClosed_component hLc t
  refine ⟨P ∩ Rᶜ, hPo.inter hRc.isOpen_compl, ⟨hcP, fun hxR => ?_⟩, ?_⟩
  · simp only [hR, mem_iUnion] at hxR
    obtain ⟨t, ⟨ht, htX⟩, hxt⟩ := hxR
    refine htX ?_
    rw [hX, ← connectedComponentIn_eq hxt]
    exact mem_connectedComponentIn ht.1
  · rintro z ⟨⟨hzP, hzR⟩, hzM⟩
    have hzL : z ∈ L := ⟨hzM, subset_closure hzP⟩
    obtain ⟨t, ht, htz⟩ := hmeet z hzL
    by_cases htX : t ∈ X
    · rw [hX, connectedComponentIn_eq htX, ← connectedComponentIn_eq htz]
      exact mem_connectedComponentIn hzL
    · refine (hzR (mem_biUnion (show t ∈ T \ X from ⟨ht, htX⟩) ?_)).elim
      rw [← connectedComponentIn_eq htz]
      exact mem_connectedComponentIn hzL

end RayCopy

/-- **Every puzzle period has a copy.** -/
theorem exists_rayCopy (hc : c ∈ MandelbrotSet) (hq : PuzzlePeriod c q) : Nonempty (RayCopy c q) := by
  obtain ⟨hq1, k, σ, θ, A, p, ρ, hk, hp, hρ, hθ, hper, hl, hrep, htwo, hall, hmin⟩ := hq
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have h₀ := exists_raySystem hc hθ hl hp hrep
  have hy : ∀ N, (0 : ℂ) ∈ (h₀.base hρ).domain N := fun N => connectedComponentIn_nonempty_iff.1 ⟨_, hall N⟩
  have hcA : ∀ i, A i ≠ c := fun i e => by
    have h1 : (fc c)^[1] 0 ∉ sysGraph σ θ c := (hy 1).2
    refine h1 ?_
    rw [h₀.graph_eq]
    exact ⟨i, Or.inl ((fc_zero_eq c).trans e.symm)⟩
  obtain ⟨W, Y, hWo, hcW, hY, hcl, hYM, hYn, hWr, hsys, hconv⟩ := exists_convex_domain hc hθ hp hper hl hrep hcA htwo
  have F := raySystemInner hWo hsys (h₀.saturated_of_periodic hp hper)
  obtain ⟨y, hyY⟩ := hYn inferInstance
  exact ⟨{ W := W, Y := Y, Γ := sysGraph σ θ, Θ := SysAngle θ, ρ := ρ, m := p, fam := F, one_le := hp, finite := hY, bound := hcl, out := ⟨y, hYM y hyY⟩, rays := hWr, pos := hρ, mem := hcW
           sys := ⟨k, σ, θ, p, hk, hp, rfl, hθ, hper, hconv, fun x hx => by
             obtain ⟨E, A', h, h1⟩ := hsys x hx
             exact ⟨E, A', h, fun i => by obtain ⟨j, h2, h3⟩ := htwo i; exact ⟨j, (h1 _ _).2 h2, h3⟩⟩⟩
           rep := fun x hx _ z hz hG0 => by
             obtain ⟨E, A', h, -⟩ := hsys x hx
             exact h.repelling_of_mem_graph (l := 0) hp hper hz hG0
           dom := F.mem_famDom_of_zero hρ hcW hy, ret := hall, least := hmin }⟩

/-- **The necklace statement, by rays**: at every `c ∈ M` with puzzle periods without a bound the copies of period `q` shrink for `q → ∞`. -/
def RayNecklace : Prop :=
  ∀ c ∈ MandelbrotSet, (∀ D, ∃ q, D < q ∧ PuzzlePeriod c q) → ∀ ε > 0, ∃ Q, ∀ q, Q ≤ q → ∀ C : RayCopy c q, diam C.carrier < ε

/-- **The necklace statement by rays implies that `M` is locally connected.** The proof uses nothing of the external project. -/
theorem locallyConnectedSpace_of_rayNecklace (h : RayNecklace) : LocallyConnectedSpace MandelbrotSet := by
  rw [MLC.Research.locallyConnectedSpace_iff_pointwise]
  rintro ⟨c, hc⟩
  by_cases hD : ∃ D, ∀ q, PuzzlePeriod c q → q ≤ D
  · obtain ⟨D, hD⟩ := hD
    obtain ⟨R⟩ := nonempty_parameterRealization_of_puzzlePeriods_le hc hD (MLC.Research.ReturnBudget.ofBound 1 one_pos)
    exact R.locallyConnectedAt hc (MLC.Research.ReturnBudget.ofBound_linearLossControl 1 one_pos)
  · push Not at hD
    intro U hU
    obtain ⟨O, hO, hOU⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
    obtain ⟨Q, hQ⟩ := h c hc (fun D => (hD D).imp fun q hq => ⟨hq.2, hq.1⟩) ε hε
    obtain ⟨q, hq, hqQ⟩ := hD Q
    obtain ⟨C⟩ := exists_rayCopy hc hq
    have hsub : C.carrier ⊆ ball c ε := fun x hx => mem_ball.2 ((dist_le_diam_of_mem C.isCompact.isBounded hx C.self_mem).trans_lt (hQ q hqQ.le C))
    obtain ⟨X, hXM, hcX, hXc, hXε, V, hV, hcV, hVX⟩ := C.exists_nhd hc hsub
    refine ⟨Subtype.val ⁻¹' X, ?_, ?_, fun x hx => hOU (hεO (hXε hx))⟩
    · exact mem_of_superset ((hV.preimage continuous_subtype_val).mem_nhds hcV) fun x hx => hVX ⟨hx, x.2⟩
    · refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hXM]

end

end MLC.Quadratic

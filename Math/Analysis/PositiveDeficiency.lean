module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-! Self-adjointness from the real negative deficiency space of a positive operator. -/

public section

noncomputable section

open LinearPMap Set
open scoped InnerProductSpace Topology

namespace WP.V5.Spectral.OperatorFormCore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The shift by one on the original operator graph. -/
private def graphPositiveShift (A : E →ₗ.[ℂ] E) : A.graph →L[ℂ] E :=
  ((ContinuousLinearMap.snd ℂ E E) + (ContinuousLinearMap.fst ℂ E E)).comp A.graph.subtypeL

private theorem complex_inner_self_re (x : E) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) x

private theorem norm_le_graphPositiveShift (A : E →ₗ.[ℂ] E)
    (hPos : ∀ v : A.domain, 0 ≤ (inner ℂ (v : E) (A v)).re) (p : A.graph) :
    ‖p‖ ≤ 2 * ‖graphPositiveShift A p‖ := by
  obtain ⟨v, hv, hAv⟩ := A.mem_graph_iff.mp p.property
  have hInner : 0 ≤ (inner ℂ p.val.1 p.val.2).re := by
    rw [← hv, ← hAv]
    exact hPos v
  have hShift : graphPositiveShift A p = p.val.2 + p.val.1 := rfl
  have hBound : ‖p.val.1‖ ^ 2 ≤ ‖p.val.1‖ * ‖graphPositiveShift A p‖ := by
    calc
      _ ≤ (inner ℂ p.val.1 (graphPositiveShift A p)).re := by
        rw [hShift, inner_add_right, Complex.add_re, complex_inner_self_re]
        exact le_add_of_nonneg_left hInner
      _ ≤ ‖inner ℂ p.val.1 (graphPositiveShift A p)‖ := Complex.re_le_norm _
      _ ≤ _ := norm_inner_le_norm _ _
  have hFirst : ‖p.val.1‖ ≤ ‖graphPositiveShift A p‖ := by
    refine le_of_not_gt fun hlt ↦ ?_
    have hFirstPos : 0 < ‖p.val.1‖ := (norm_nonneg _).trans_lt hlt
    have hContr := mul_lt_mul_of_pos_left hlt hFirstPos
    rw [← pow_two] at hContr
    exact (not_lt_of_ge hBound) hContr
  have hSecond : ‖p.val.2‖ ≤ 2 * ‖graphPositiveShift A p‖ := by
    calc
      _ = ‖graphPositiveShift A p - p.val.1‖ := by rw [hShift, add_sub_cancel_right]
      _ ≤ ‖graphPositiveShift A p‖ + ‖p.val.1‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add_right hFirst _
  change max ‖p.val.1‖ ‖p.val.2‖ ≤ _
  refine max_le (hFirst.trans ?_) hSecond
  rw [two_mul]
  exact le_add_of_nonneg_right (norm_nonneg _)

/-- For a densely defined, closed, symmetric nonnegative operator, the
vanishing of the kernel of its adjoint shifted by one implies self-adjointness. -/
theorem selfAdjoint_of_nonnegative_of_adjoint_neg_one [CompleteSpace E]
    (A : E →ₗ.[ℂ] E) (hDense : Dense (A.domain : Set E)) (hClosed : A.IsClosed)
    (hSymm : A.IsFormalAdjoint A)
    (hPos : ∀ v : A.domain, 0 ≤ (inner ℂ (v : E) (A v)).re)
    (hDeficiency : ∀ y : E, (y, -y) ∈ A.adjoint.graph → y = 0) :
    IsSelfAdjoint A := by
  let B := graphPositiveShift A
  let R := B.range
  letI : IsClosed (A.graph : Set (E × E)) := hClosed
  letI : CompleteSpace A.graph := IsClosed.completeSpace_coe
  have hAnti : AntilipschitzWith 2 B := by
    apply AntilipschitzWith.of_le_mul_dist
    intro p q
    simpa [B, dist_eq_norm, _root_.map_sub] using norm_le_graphPositiveShift A hPos (p - q)
  have hRangeClosed : IsClosed (R : Set E) := hAnti.isClosed_range B.uniformContinuous
  have hOrth : Rᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    rw [Submodule.mem_bot]
    apply hDeficiency y
    rw [LinearPMap.adjoint_graph_eq_graph_adjoint hDense, Submodule.mem_adjoint_iff]
    intro a b hab
    let p : A.graph := ⟨(a, b), hab⟩
    have hp : B p ∈ R := ⟨p, rfl⟩
    have hz := (R.mem_orthogonal y).mp hy (B p) hp
    change inner ℂ (b + a) y = 0 at hz
    change inner ℂ b y - inner ℂ a (-y) = 0
    rwa [inner_neg_right, sub_neg_eq_add, ← inner_add_left]
  have hRange (w : E) : w ∈ R := by
    have hTop : R.topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, hOrth, Submodule.bot_orthogonal_eq_top]
    have hw : w ∈ R.topologicalClosure := by
      rw [hTop]
      exact Submodule.mem_top
    change w ∈ closure (R : Set E) at hw
    rwa [hRangeClosed.closure_eq] at hw
  have hIncl : A.graph ≤ A.adjoint.graph :=
    LinearPMap.le_graph_of_le (hSymm.le_adjoint hDense)
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply LinearPMap.eq_of_eq_graph
  refine le_antisymm (fun p hp ↦ ?_) hIncl
  obtain ⟨q, hq⟩ := hRange (p.2 + p.1)
  have hqSum : q.val.2 + q.val.1 = p.2 + p.1 := hq
  have hNeg : p.2 - q.val.2 = -(p.1 - q.val.1) := by
    apply eq_neg_of_add_eq_zero_left
    rw [sub_add_sub_comm, ← hqSum, sub_self]
  have hDiff : p - q.val ∈ A.adjoint.graph := A.adjoint.graph.sub_mem hp (hIncl q.property)
  have hDef : (p.1 - q.val.1, -(p.1 - q.val.1)) ∈ A.adjoint.graph := by
    rw [← hNeg]
    exact hDiff
  have hZero := hDeficiency (p.1 - q.val.1) hDef
  have heq : p = q.val := Prod.ext (sub_eq_zero.mp hZero)
    (sub_eq_zero.mp (by rw [hNeg, hZero, neg_zero]))
  rw [heq]
  exact q.property

end WP.V5.Spectral.OperatorFormCore

set_option linter.hashCommand false in
#print axioms WP.V5.Spectral.OperatorFormCore.selfAdjoint_of_nonnegative_of_adjoint_neg_one

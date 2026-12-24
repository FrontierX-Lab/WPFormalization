import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMoments
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexChartTopProduct

/-! Homogeneous projection integrals are given by the pointwise fibre moments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {W : Type} [MeasurableSpace W] {ρ : Measure W}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}

open scoped DirectSum

namespace FibreCharts

section Product

variable [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
variable (D : FibreCharts F U V ρ)

omit [∀ i, LocallyOfFiniteType (Y i).ground] in
theorem projected [SFinite ρ] {p q : ℕ} (h : p + q = e)
    (β : (realDiagram S).closedForms (2 * p)) (α : (realDiagram R).closedForms (2 * q)) :
    (realDiagram S).integrateEven e (V.pair S)
        (incForm S p β * F.evenRingPullback (incForm R q α)) =
    ∑ j, ∫ x, D.moment ((Nat.mul_add 2 p q).symm.trans (congrArg (2 * ·) h)) β.val j x
      (α.val.val (U.normalized R j).target x) := by
  have hp : F.evenRingPullback (incForm R q α) = incForm S q (F.pullbackClosed (2 * q) α) := by
    unfold incForm
    rw [F.evenRingPullback_of, F.pullbackQuotient_mk]
  rw [hp, product_integral S V h]
  exact D.push_integral _ β.val α.val

omit [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground] in
theorem single_top (R : P.Pairs) (U : FiniteCover P N)
    (α : (realDiagram R).closedForms (2 * d)) :
    (realDiagram R).integrateEven d (U.pair R) (incForm R d α) =
    ∑ j, ∫ x, coefficient R U rfl α.val j x := by
  unfold incForm
  rw [integrate_single]
  exact U.pair_mk R α

end Product

set_option synthInstance.maxHeartbeats 170000 in
-- Use the graded structure determined by the even summands.
set_option maxHeartbeats 1200000 in
-- Compare the wedge of two curvature representatives in degree four.
theorem square_form (R : P.Pairs) {L : OpenComplexLineFrames (realDiagram R)}
    (c : OpenComplexLineConnection (realDiagram R) L) :
    c.inEvenRing ^ 2 = incForm R 2 ((realDiagram R).closedWedge 2 2
      ⟨c.curvature, c.differential_curvature⟩ ⟨c.curvature, c.differential_curvature⟩) := by
  let C := realDiagram R
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := C.evenClassGCommRing.toGCommSemiring
  rw [pow_two]
  unfold OpenComplexLineConnection.inEvenRing
  rw [DirectSum.of_mul_of]
  rfl

end FibreCharts

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

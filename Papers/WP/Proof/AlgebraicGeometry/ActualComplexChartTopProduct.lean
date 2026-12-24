import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreCharts

/-! Evaluate a homogeneous product on the original chart cutoffs and oriented bases. -/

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

variable (R : P.Pairs) (U : FiniteCover P N)

private def move {p q : ℕ} (h : p = q) :
    (realDiagram R).closedFormQuotient p ≃ₗ[ℝ] (realDiagram R).closedFormQuotient q := by
  subst q
  exact LinearEquiv.refl ℝ _

private theorem coefficient_pair [∀ i, LocallyOfFiniteType (Y i).ground]
    {p : ℕ} (h : p = 2 * d) (α : (realDiagram R).closedForms p) :
    U.pair R (move R h (((realDiagram R).exactForms p).mkQ α)) =
      ∑ j, ∫ x, coefficient R U h α.val j x := by
  subst p
  exact U.pair_mk R α

theorem integrate_single (I : (realDiagram R).evenClass d →ₗ[ℝ] ℝ)
    (x : (realDiagram R).evenClass d) :
    (realDiagram R).integrateEven d I (DirectSum.of (realDiagram R).evenClass d x) = I x := by
  let C := realDiagram R
  change I (DirectSum.component ℝ ℕ C.evenClass d (DirectSum.lof ℝ ℕ C.evenClass d x)) = _
  rw [DirectSum.component.of, dite_eq_left rfl]

def incForm (p : ℕ) (α : (realDiagram R).closedForms (2 * p)) :=
  DirectSum.of (realDiagram R).evenClass p (((realDiagram R).exactForms (2 * p)).mkQ α)

set_option synthInstance.maxHeartbeats 170000 in
-- Identify the quotient structures for all homogeneous summands.
set_option maxHeartbeats 1300000 in
-- Transport the wedge product to top degree before applying the chart integral.
theorem product_integral [∀ i, LocallyOfFiniteType (Y i).ground]
    {p q : ℕ} (h : p + q = d) (α : (realDiagram R).closedForms (2 * p))
    (β : (realDiagram R).closedForms (2 * q)) :
    (realDiagram R).integrateEven d (U.pair R) (incForm R p α * incForm R q β) =
    ∑ j, ∫ x, coefficient R U ((Nat.mul_add 2 p q).symm.trans (congrArg (2 * ·) h))
      ((realDiagram R).wedge α.val β.val) j x := by
  subst d
  let C := realDiagram R
  let _ : ∀ i, AddCommMonoid (C.evenClass i) := fun i =>
    inferInstanceAs (AddCommMonoid (C.closedFormQuotient (2 * i)))
  let _ : DirectSum.GCommRing C.evenClass := C.evenClassGCommRing
  let _ : DirectSum.GCommSemiring C.evenClass := C.evenClassGCommRing.toGCommSemiring
  unfold incForm
  rw [DirectSum.of_mul_of, integrate_single]
  exact coefficient_pair R U (Nat.mul_add 2 p q).symm
    (C.closedWedge (2 * p) (2 * q) α β)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

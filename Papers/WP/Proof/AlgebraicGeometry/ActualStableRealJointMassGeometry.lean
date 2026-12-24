import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointMassLimits
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Separate positive lengths, the one-sided cusp limit, and the closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading

def ClosedPairing : Prop :=
  ∀ (g : ℕ) (_ : 2 ≤ g),
    let D := cohomologyData g 0
    (actualWPModuliMeasure g 0 0 Set.univ).toReal =
      D.integral (D.wpClass ^ WP.dimension g 0) / (WP.dimension g 0).factorial

theorem closed_value (g : ℕ) (hs : WP.Stable g 0) :
    let D := cohomologyData g 0
    boundaryValue g 0 0 =
      D.integral (D.wpClass ^ WP.dimension g 0) / (WP.dimension g 0).factorial := by
  unfold boundaryValue
  rw [← physical_shifted_class_integral_eq_boundary_polynomial _ hs]
  simp

theorem Leading.MassIdentity.full (h : MassIdentity) (c : CuspLimit) (z : ClosedPairing)
    (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L := by
  cases n with
  | zero =>
    rw [Subsingleton.elim L 0]
    exact (z g (by unfold WP.Stable at hs; omega)).trans (closed_value g hs).symm
  | succ n => exact h.labelled c (Nat.succ_pos n) hs L hL

def Leading.MassIdentity.geometry (h : MassIdentity) (c : CuspLimit) (z : ClosedPairing)
    (P : WP.PsiTheory) : WeilPeterssonGeometry.{0,0} P :=
  actualWeilPeterssonGeometryOfVolumeComparison (h.realization P) (h.full c z)

theorem Leading.MassIdentity.parent (h : MassIdentity) (c : CuspLimit) (z : ClosedPairing)
    (P : WP.PsiTheory) :
    (h.geometry c z P).toIntersectionRealization = h.realization P := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

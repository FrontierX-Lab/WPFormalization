import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPZeroSeed
import Papers.WP.Proof.External.Classical.ActualPartitionRealizationCriterion

/-! Realization on the joint geometric atlas is equivalent to the higher-genus boundary law. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting

open WP.External WP.Analysis.DifferentialPolynomials

theorem actual_intersection_iff :
    (∃ J : IntersectionRealization.{0} topologicalPsiTheory, OnJointAtlas J.classes) ↔
      HigherBoundary := by
  constructor
  · rintro ⟨J, hJ⟩
    have he := (signed_identity J.classes hJ).symm.trans
      (TopPairing.geometricPsi_eq_of_realization J)
    exact actual_measured_from_three.mp
      ((volume_iff_descendants topologicalPsiTheory).mpr ⟨he, actual_closed_pairing⟩)
  intro h
  let b := actual_boundary_from_three.mpr h
  rw [WP.PsiTheory.eq_of_unique topologicalPsiTheory (actualPsiTheory b)]
  exact ⟨geometricIntersection b, cohomologyData_atlas⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting

import Papers.WP.Proof.Geometry.ProperSupportReconstruction.Reconstruction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.MeasuredGeometry.ProperGPSupport
open Set

 theorem properGP_representative_inf_eq (X Y : ProperPointedMeasured) :
    localGPDistance (toProperGP X) (toProperGP Y) = localGP X Y := by
  exact RepresentativeInfimum.representative_inf_eq
    (fun A B : ProperPointedMeasured => RootedSupportIsometry A.toPointedMeasured B.toPointedMeasured)
    localGP ProperZero.proper_support_relation_equivalence
    (RepresentativeInfimum.distance_invariant _ localGP ProperZero.localGP_symm
      ProperZero.localGP_triangle localGP_zero_iff_support_isometry) X Y

/-- Full exact ORIGINAL support/root GP metric, without importing a GHP
bundle with its Hausdorff term erased. -/
theorem localGP_metric_axioms_proved :
    (∀ x y, 0 ≤ localGPDistance x y) ∧
    (∀ x y, localGPDistance x y = localGPDistance y x) ∧
    (∀ x y z, localGPDistance x z ≤ localGPDistance x y + localGPDistance y z) ∧
    (∀ x y, localGPDistance x y = 0 ↔ x = y) := by
  have hm := RepresentativeInfimum.metric_laws
    (fun A B : ProperPointedMeasured => RootedSupportIsometry A.toPointedMeasured B.toPointedMeasured)
    localGP (fun X => ProperZero.support_refl X.toPointedMeasured)
    ProperZero.localGP_nonneg ProperZero.localGP_symm ProperZero.localGP_triangle
    localGP_zero_iff_support_isometry
  simpa only [ProperGP, localGPDistance, toProperGP] using hm

end WP.V5.MeasuredGeometry.ProperGPSupport

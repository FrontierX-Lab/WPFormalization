import Papers.WP.Proof.Analysis.Cohomology.RealRingNormalForm
import Mathlib.Algebra.DualNumber

/-! The original actual real de Rham cup ring is isomorphic to the dual numbers.
The generator maps to the same intrinsic normalized O(1) curvature class. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveCohomologyComputation
open ProjectiveRealCohomology

 def curvatureDualMap : DualNumber ℝ →ₐ[ℝ] RealProjectiveEvenCohomology :=
  DualNumber.lift ⟨(Algebra.ofId ℝ RealProjectiveEvenCohomology, realCurvatureClass),
    realCurvatureClass_square, fun _ => Commute.all _ _⟩

 theorem curvatureDualMap_apply (p : DualNumber ℝ) :
    curvatureDualMap p = p.fst • 1 + p.snd • realCurvatureClass := by
  rw [curvatureDualMap, DualNumber.lift_apply_apply]
  change algebraMap ℝ RealProjectiveEvenCohomology p.fst +
    algebraMap ℝ RealProjectiveEvenCohomology p.snd * realCurvatureClass = _
  rw [Algebra.algebraMap_eq_smul_one, ← Algebra.smul_def]

 theorem curvatureDualMap_bijective : Function.Bijective curvatureDualMap := by
  constructor
  · intro p q h
    rw [curvatureDualMap_apply, curvatureDualMap_apply, real_normal_form_unique] at h
    exact TrivSqZeroExt.ext h.1 h.2
  · intro x
    refine ⟨⟨constantTerm x, realEvenPairing x⟩, ?_⟩
    rw [curvatureDualMap_apply]
    exact (real_class_normal_form x).symm

/-- An isomorphism of the previously constructed actual real cup ring; the
source ring is not replaced by a model and its product is unchanged. -/
 def realEvenDualNumberEquiv : RealProjectiveEvenCohomology ≃ₐ[ℝ] DualNumber ℝ :=
  (AlgEquiv.ofBijective curvatureDualMap curvatureDualMap_bijective).symm

 theorem realEvenDualNumberEquiv_inverse (p : DualNumber ℝ) :
    realEvenDualNumberEquiv.symm p = p.fst • 1 + p.snd • realCurvatureClass := curvatureDualMap_apply p

 theorem realEvenDualNumberEquiv_coordinates (x : RealProjectiveEvenCohomology) :
    realEvenDualNumberEquiv x = ⟨constantTerm x, realEvenPairing x⟩ := by
  apply realEvenDualNumberEquiv.symm.injective
  rw [realEvenDualNumberEquiv.symm_apply_apply, realEvenDualNumberEquiv_inverse]
  exact real_class_normal_form x

 theorem realEvenDualNumberEquiv_curvature :
    realEvenDualNumberEquiv realCurvatureClass = DualNumber.eps := by
  rw [realEvenDualNumberEquiv_coordinates, constantTerm_curvature, realEvenPairing_curvature]
  rfl

 theorem realEvenDualNumberEquiv_integral (x : RealProjectiveEvenCohomology) :
    (realEvenDualNumberEquiv x).snd = realEvenPairing x := by
  rw [realEvenDualNumberEquiv_coordinates]
  rfl

end WP.Geometry.ProjectiveCohomologyComputation

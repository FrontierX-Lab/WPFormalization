import Papers.WP.Proof.Local.AreaRootedClasses.RootClassBorel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.AreaRootedClasses
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.MeasuredGeometry

/-- EXACT equality with the original fixed-surface uniform-area root law.
The original root is retained even in any cusp tail; angular averaging is
forgotten only at the actual whole measured-isometry class. -/
theorem surfaceGHPLaw_eq_areaRoot (C : QuotientClassicalGeometry) (Gamma : CofiniteSurfaceGroup) :
    surfaceGHPLaw C Gamma=(areaRootLaw Gamma.val).map
      (fun p : OrbitSurface Gamma.val => toProperGHP (quotientPointedAt C Gamma.val p)) := by
  let := rotationAngleLaw_isProbability
  let g : OrbitSurface Gamma.val → ProperGHP := fun p => toProperGHP (quotientPointedAt C Gamma.val p)
  have hg : Measurable g := measurable_quotientClassAt C Gamma.val
  apply Measure.ext
  intro s hs
  rw [surfaceGHPLaw,Measure.map_apply (measurable_quotientClass C) hs,
    surfaceFrameLaw_apply Gamma _ (hs.preimage (measurable_quotientClass C)),
    Measure.map_apply hg hs,areaRootLaw,Measure.smul_apply,smul_eq_mul,area,
    Measure.map_apply (measurable_projection Gamma.val) (hs.preimage hg),
    Measure.restrict_apply ((hs.preimage hg).preimage (measurable_projection Gamma.val))]
  congr 1
  have he : {p : ℍ × ℝ | p.1 ∈ dirichletDomain Gamma.val ∧
      reframedSurface Gamma.val (modelFrame p) ∈ quotientClass C ⁻¹' s} =
      ((projection Gamma.val ⁻¹' (g ⁻¹' s)) ∩ dirichletDomain Gamma.val) ×ˢ (univ : Set ℝ) := by
    ext p
    simp only [mem_ofPred_eq,mem_preimage,mem_prod,mem_inter_iff,mem_univ,and_true]
    rw [quotientClass_modelFrame_eq_rootAt]
    exact and_comm
  rw [he,Measure.prod_prod,measure_univ,mul_one]

end WP.V5.Local.AreaRootedClasses

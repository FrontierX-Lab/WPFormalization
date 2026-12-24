import Papers.WP.Proof.Local.AreaRootedBalls.RootBall
import Papers.WP.Proof.Local.AreaRootedClasses.WPBind

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal
namespace WP.V5.Local.AreaRootedBalls
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedClasses WP.V5.MeasuredGeometry

/-- Actual area/angle-rooted subgroup followed by the literal ambient ball.
Measurability is proved before any probability assertion. -/
def surfaceBallLaw (C : QuotientClassicalGeometry) (Gamma : CofiniteSurfaceGroup)
    (r : ℝ≥0) : Measure CompactGHP :=
  (surfaceFrameLaw Gamma).map (fun Delta => quotientBall C Delta r)

theorem measurable_surfaceBallLaw (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    Measurable (fun Gamma => surfaceBallLaw C Gamma r) :=
  (Measure.measurable_map (fun Delta => quotientBall C Delta r)
    (measurable_quotientBall C r)).comp measurable_surfaceFrameLaw

instance surfaceBallLaw_isProbability (C : QuotientClassicalGeometry)
    (Gamma : CofiniteSurfaceGroup) (r : ℝ≥0) :
    IsProbabilityMeasure (surfaceBallLaw C Gamma r) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_quotientBall C r).aemeasurable).mpr inferInstance

theorem surfaceBallLaw_eq_areaRoot (C : QuotientClassicalGeometry)
    (Gamma : CofiniteSurfaceGroup) (r : ℝ≥0) :
    surfaceBallLaw C Gamma r = (areaRootLaw Gamma.val).map
      (fun p : OrbitSurface Gamma.val => quotientBallAt C Gamma.val p r) := by
  let := rotationAngleLaw_isProbability
  let g : OrbitSurface Gamma.val → CompactGHP := fun p => quotientBallAt C Gamma.val p r
  have hg : Measurable g := measurable_quotientBallAt_proved C Gamma.val r
  apply Measure.ext
  intro s hs
  rw [surfaceBallLaw, Measure.map_apply (measurable_quotientBall C r) hs,
    surfaceFrameLaw_apply Gamma _ (hs.preimage (measurable_quotientBall C r)),
    Measure.map_apply hg hs, areaRootLaw, Measure.smul_apply, smul_eq_mul, area,
    Measure.map_apply (measurable_projection Gamma.val) (hs.preimage hg),
    Measure.restrict_apply ((hs.preimage hg).preimage (measurable_projection Gamma.val))]
  congr 1
  have he : {p : ℍ × ℝ | p.1 ∈ dirichletDomain Gamma.val ∧
      reframedSurface Gamma.val (modelFrame p) ∈ (fun Delta => quotientBall C Delta r) ⁻¹' s} =
      ((projection Gamma.val ⁻¹' (g ⁻¹' s)) ∩ dirichletDomain Gamma.val) ×ˢ (univ : Set ℝ) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_inter_iff, mem_univ, and_true]
    rw [quotientBall_modelFrame_eq_rootAt]
    exact and_comm
  rw [he, Measure.prod_prod, measure_univ, mul_one]

end WP.V5.Local.AreaRootedBalls

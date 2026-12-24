import Papers.WP.Proof.Analysis.Cohomology.RealTopCohomology

/-! The genuine real H2 quotient embeds naturally in the already constructed
real even cup ring, using the very same real-valued form representatives. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open ProjectiveDeRham ProjectiveWedge ProjectiveRealCohomology

local instance : Module ℝ realProjectiveDGA.evenCycles := Algebra.toModule

 def realTopCycle (w : realAtlasForms 2) : realProjectiveDGA.evenCycles :=
  ⟨⟨(0, 0, w.val), by
    change (conjugateForm 0 0, conjugateForm 1 0, conjugateForm 2 w.val) = (0, 0, w.val)
    rw [map_zero, map_zero, w.property]⟩, by
    constructor
    · apply Subtype.ext
      change (0, atlasDifferential 0 0, atlasDifferential 1 0) = (0, 0, 0)
      simp only [map_zero]
    · apply Subtype.ext
      change (0, -(0 : atlasForms 1), w.val) = (0, 0, w.val)
      rw [neg_zero]⟩

 def realTopCycleLinear : realAtlasForms 2 →ₗ[ℝ] realProjectiveDGA.evenCycles where
  toFun := realTopCycle
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    change (0, 0, a.val + b.val) = (0 + 0, 0 + 0, a.val + b.val)
    simp only [zero_add]
  map_smul' r a := by
    apply Subtype.ext
    apply Subtype.ext
    change (0, 0, r • a.val) = (r • 0, r • 0, r • a.val)
    simp only [smul_zero]

 def realTopCupClass : realAtlasForms 2 →ₗ[ℝ] RealProjectiveEvenCohomology :=
  realProjectiveDGA.evenClassMap.toLinearMap.comp realTopCycleLinear

 def realOneTotal (a : realAtlasForms 1) : RealTotalForm :=
  ⟨(0, a.val, 0), by
    change (conjugateForm 0 0, conjugateForm 1 a.val, conjugateForm 2 0) = (0, a.val, 0)
    rw [map_zero, a.property, map_zero]⟩

 theorem realTopCupClass_exact (a : realAtlasForms 1) : realTopCupClass (realAtlasDifferential 1 a) = 0 := by
  change Ideal.Quotient.mk realProjectiveDGA.evenBoundaries (realTopCycle (realAtlasDifferential 1 a)) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine ⟨realOneTotal a, ?_⟩
  apply Subtype.ext
  change (0, atlasDifferential 0 0, atlasDifferential 1 a.val) = (0, 0, atlasDifferential 1 a.val)
  rw [map_zero]

 def realTopCupInclusion : RealProjectiveH2 →ₗ[ℝ] RealProjectiveEvenCohomology :=
  realExactTwoForms.liftQ realTopCupClass (by
    rintro w ⟨a, rfl⟩
    exact realTopCupClass_exact a)

@[simp] theorem realTopCupInclusion_class (w : realAtlasForms 2) :
    realTopCupInclusion (realTwoClass w) = realTopCupClass w := rfl

 theorem realTopCupInclusion_pairing (x : RealProjectiveH2) :
    realEvenPairing (realTopCupInclusion x) = realTopPairing x := by
  obtain ⟨w, rfl⟩ := realExactTwoForms.mkQ_surjective x
  rfl

 theorem realTopCupInclusion_injective : Function.Injective realTopCupInclusion := by
  intro x y h
  apply realTopPairing_injective
  rw [← realTopCupInclusion_pairing x, ← realTopCupInclusion_pairing y, h]

 theorem realTopCupInclusion_curvature : realTopCupInclusion normalizedRealTwoClass = realCurvatureClass := rfl

/-- Every actual real top class in the even cup ring is determined by its
actual integral, as a multiple of the same normalized intrinsic curvature class. -/
 theorem realTopCupClass_eq_integral_curvature (w : realAtlasForms 2) :
    realTopCupClass w = realTopIntegral w • realCurvatureClass := by
  have h := congrArg realTopCupInclusion (realTopClass_eq_integral_curvature w)
  simpa only [realTopCupInclusion_class, map_smul, realTopCupInclusion_curvature] using h

end WP.Geometry.ProjectiveH2Construction

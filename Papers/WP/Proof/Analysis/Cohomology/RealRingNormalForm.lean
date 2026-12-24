import Papers.WP.Proof.Analysis.Cohomology.EvenRepresentatives

/-! Every class in the original actual real cup ring has a unique constant and
normalized-curvature component, measured by genuine evaluation and integration. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveCohomologyComputation
open ProjectiveDeRham ProjectiveWedge ProjectiveRealCohomology ProjectiveH2Construction

local instance : Module ℝ realProjectiveDGA.evenCycles := Algebra.toModule

 theorem real_class_normal_form (x : RealProjectiveEvenCohomology) :
    x = constantTerm x • 1 + realEvenPairing x • realCurvatureClass := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℝ realProjectiveDGA.evenBoundaries x
  have h := congrArg realProjectiveDGA.evenClassMap (even_representative_split a)
  have ha := realProjectiveDGA.evenClassMap.toLinearMap.map_add' (cycleConstantTerm a • 1) (realTopCycle (evenTopComponent a))
  have hs := realProjectiveDGA.evenClassMap.toLinearMap.map_smul' (cycleConstantTerm a) 1
  have ho := realProjectiveDGA.evenClassMap.toRingHom.map_one
  change realProjectiveDGA.evenClassMap (cycleConstantTerm a • 1 + realTopCycle (evenTopComponent a)) = realProjectiveDGA.evenClassMap (cycleConstantTerm a • 1) + realProjectiveDGA.evenClassMap (realTopCycle (evenTopComponent a)) at ha
  change realProjectiveDGA.evenClassMap (cycleConstantTerm a • 1) = cycleConstantTerm a • realProjectiveDGA.evenClassMap 1 at hs
  change realProjectiveDGA.evenClassMap 1 = 1 at ho
  rw [ha, hs, ho] at h
  change realProjectiveDGA.evenClassMap a = cycleConstantTerm a • 1 +
    realTopCupClass (evenTopComponent a) at h
  rw [realTopCupClass_eq_integral_curvature] at h
  exact h

 theorem constantTerm_normal_form (r s : ℝ) :
    constantTerm (r • 1 + s • realCurvatureClass) = r := by
  rw [map_add, map_smul, map_smul, constantTerm_one, constantTerm_curvature]
  simp

 theorem realEvenPairing_normal_form (r s : ℝ) :
    realEvenPairing (r • 1 + s • realCurvatureClass) = s := by
  rw [map_add, map_smul, map_smul, realEvenPairing_one, realEvenPairing_curvature]
  simp

 theorem real_normal_form_unique (r s u v : ℝ) :
    r • (1 : RealProjectiveEvenCohomology) + s • realCurvatureClass =
      u • 1 + v • realCurvatureClass ↔ r = u ∧ s = v := by
  constructor
  · intro h
    exact ⟨by simpa only [constantTerm_normal_form] using congrArg constantTerm h,
      by simpa only [realEvenPairing_normal_form] using congrArg realEvenPairing h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

 theorem real_class_ext {x y : RealProjectiveEvenCohomology}
    (h0 : constantTerm x = constantTerm y) (h2 : realEvenPairing x = realEvenPairing y) : x = y := by
  conv_lhs => rw [real_class_normal_form x]
  conv_rhs => rw [real_class_normal_form y]
  rw [h0, h2]

 def realClassCoordinates : RealProjectiveEvenCohomology ≃ₗ[ℝ] ℝ × ℝ where
  toFun x := (constantTerm x, realEvenPairing x)
  invFun p := p.1 • 1 + p.2 • realCurvatureClass
  left_inv x := (real_class_normal_form x).symm
  right_inv p := Prod.ext (constantTerm_normal_form p.1 p.2) (realEvenPairing_normal_form p.1 p.2)
  map_add' a b := Prod.ext (map_add constantTerm a b) (map_add realEvenPairing a b)
  map_smul' r a := Prod.ext (map_smul constantTerm r a) (map_smul realEvenPairing r a)

 theorem real_normal_form_mul (r s u v : ℝ) :
    (r • (1 : RealProjectiveEvenCohomology) + s • realCurvatureClass) *
      (u • 1 + v • realCurvatureClass) =
      (r * u) • 1 + (r * v + s * u) • realCurvatureClass := by
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
    realCurvatureClass_square, smul_zero, add_zero, add_smul]
  simp only [mul_comm u r, mul_comm v r, mul_comm u s]
  abel

 theorem real_class_mul (x y : RealProjectiveEvenCohomology) :
    x * y = (constantTerm x * constantTerm y) • 1 +
      (constantTerm x * realEvenPairing y + realEvenPairing x * constantTerm y) • realCurvatureClass := by
  calc
    x * y = (constantTerm x • 1 + realEvenPairing x • realCurvatureClass) *
        (constantTerm y • 1 + realEvenPairing y • realCurvatureClass) :=
      congrArg₂ (· * ·) (real_class_normal_form x) (real_class_normal_form y)
    _ = _ := real_normal_form_mul _ _ _ _

 theorem real_pairing_product (x y : RealProjectiveEvenCohomology) :
    realEvenPairing (x * y) = constantTerm x * realEvenPairing y +
      realEvenPairing x * constantTerm y := by
  rw [real_class_mul, realEvenPairing_normal_form]

end WP.Geometry.ProjectiveCohomologyComputation

import Papers.WP.Proof.Analysis.Cohomology.RealTotalComparison

/-! The complete quotient identification preserves genuine integration, and its
cup/integration pairing is nondegenerate on the same actual projective line. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveCohomologyComputation
open ProjectiveDeRham ProjectiveWedge ProjectiveRealCohomology ProjectiveStokes


 theorem realEvenTotalEquiv_inverse_class (a : realProjectiveDGA.cycles) :
    realEvenTotalEquiv.symm (realProjectiveDGA.classMap a) =
      realProjectiveDGA.evenClassMap (closedEvenPart a) := by
  apply realEvenTotalEquiv.injective
  rw [realEvenTotalEquiv.apply_symm_apply, realEvenTotalEquiv_apply]
  exact closed_class_eq_even a

/-- For every actual closed total-form representative the algebra isomorphism
records its actual degree-zero value and actual Bochner top integral. -/
 theorem realProjectiveDualNumberEquiv_class (a : realProjectiveDGA.cycles) :
    realProjectiveDualNumberEquiv (realProjectiveDGA.classMap a) =
      ⟨(scalarCoefficient (a.val.val.1.val false) 0).re,
        (projectiveIntegral a.val.val.2.2).re⟩ := by
  change realEvenDualNumberEquiv (realEvenTotalEquiv.symm (realProjectiveDGA.classMap a)) = _
  rw [realEvenTotalEquiv_inverse_class, realEvenDualNumberEquiv_coordinates]
  rfl

 def realTotalPairing : RealProjectiveCohomology →ₗ[ℝ] ℝ :=
  realEvenPairing.comp realEvenTotalEquiv.symm.toLinearMap

 theorem realTotalPairing_class (a : realProjectiveDGA.cycles) :
    realTotalPairing (realProjectiveDGA.classMap a) = (projectiveIntegral a.val.val.2.2).re := by
  change realEvenPairing (realEvenTotalEquiv.symm (realProjectiveDGA.classMap a)) = _
  rw [realEvenTotalEquiv_inverse_class]
  rfl

 theorem realTotalPairing_actual_integral (a : realProjectiveDGA.cycles) :
    realTotalPairing (realProjectiveDGA.classMap a) =
      ∫ z : ℂ, (formDensity a.val.val.2.2 false z).re := by
  rw [realTotalPairing_class, projectiveIntegral_eq_finite_chart]
  exact (integral_re (formDensity_finite_integrable a.val.val.2.2)).symm

 theorem realTotalPairing_even (x : RealProjectiveEvenCohomology) :
    realTotalPairing (realProjectiveDGA.evenToTotal x) = realEvenPairing x := by
  change realEvenPairing (realEvenTotalEquiv.symm (realEvenTotalEquiv x)) = _
  rw [realEvenTotalEquiv.symm_apply_apply]

 theorem realTotalPairing_curvature :
    realTotalPairing (realProjectiveDGA.evenToTotal realCurvatureClass) = 1 := by
  rw [realTotalPairing_even, realEvenPairing_curvature]

 theorem realProjectiveDualNumberEquiv_integral (x : RealProjectiveCohomology) :
    (realProjectiveDualNumberEquiv x).snd = realTotalPairing x := by
  exact realEvenDualNumberEquiv_integral (realEvenTotalEquiv.symm x)

 theorem real_pairing_nondegenerate (x : RealProjectiveEvenCohomology) (hx : x ≠ 0) :
    ∃ y : RealProjectiveEvenCohomology, realEvenPairing (x * y) ≠ 0 := by
  by_cases h0 : constantTerm x = 0
  · refine ⟨1, ?_⟩
    rw [mul_one]
    intro h2
    apply hx
    rw [real_class_normal_form x, h0, h2, zero_smul, zero_smul, zero_add]
  · refine ⟨realCurvatureClass, ?_⟩
    rw [real_pairing_product, realEvenPairing_curvature, constantTerm_curvature, mul_one, mul_zero, add_zero]
    exact h0

 theorem real_total_pairing_nondegenerate (x : RealProjectiveCohomology) (hx : x ≠ 0) :
    ∃ y : RealProjectiveCohomology, realTotalPairing (x * y) ≠ 0 := by
  have h0 : realEvenTotalEquiv.symm x ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg realEvenTotalEquiv h
  obtain ⟨y, hy⟩ := real_pairing_nondegenerate (realEvenTotalEquiv.symm x) h0
  refine ⟨realEvenTotalEquiv y, ?_⟩
  have h : x * realEvenTotalEquiv y = realEvenTotalEquiv (realEvenTotalEquiv.symm x * y) := by
    have hm : realEvenTotalEquiv (realEvenTotalEquiv.symm x * y) =
        realEvenTotalEquiv (realEvenTotalEquiv.symm x) * realEvenTotalEquiv y :=
      realEvenTotalEquiv.map_mul' _ _
    rw [hm, realEvenTotalEquiv.apply_symm_apply]
  rw [h]
  change realTotalPairing (realProjectiveDGA.evenToTotal (realEvenTotalEquiv.symm x * y)) ≠ 0
  rw [realTotalPairing_even]
  exact hy

end WP.Geometry.ProjectiveCohomologyComputation

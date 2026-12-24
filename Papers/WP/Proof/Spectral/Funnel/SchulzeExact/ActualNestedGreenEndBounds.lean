import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNestedGreenEndCutoffs

/-! Boundedness of each original quotient multiplier follows from
its exact complete model readout and its actual closed support. -/

noncomputable section
set_option autoImplicit false

open Set
open WP.Geometry.HyperbolicModel
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

/-- An actual radial cutoff on a complete end chart is bounded by one
on the entire original quotient. -/
theorem norm_le_one_actual_green_cutoff_of_complete_readout
    (Γ : Subgroup SL(2, ℝ)) (V : Set ℍ) {α : Type*} (p : α → ℍ)
    (hp : V ⊆ range p) (r : α → ℝ) (a b : ℝ) (J : OrbitSurface Γ → ℝ)
    (hSupp : tsupport J ⊆ OrbitSurface.projection Γ '' V)
    (hRead : ∀ x, actualGreenEndCutoffLift V J (p x) = physicalEndExteriorCutoff a b (r x)) :
    ∀ q, ‖J q‖ ≤ 1 := by
  intro q
  by_cases hq : q ∈ tsupport J
  · obtain ⟨z,hz,rfl⟩ := hSupp hq
    obtain ⟨x,rfl⟩ := hp hz
    have h := hRead x
    rw [actualGreenEndCutoffLift,indicator_of_mem hz] at h
    change J (OrbitSurface.projection Γ (p x)) = _ at h
    rw [h,Real.norm_eq_abs]
    have hSq := physical_end_cutoffs_sq_add a b (r x)
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (physicalEndInteriorCutoff a b (r x))]
  · rw [image_eq_zero_of_notMem_tsupport hq,norm_zero]
    exact zero_le_one

/-- Both auxiliary multipliers obey the original quotient operator
norm bound in a complete chart. -/
theorem ActualNestedGreenEndCutoffs.norm_bounds {Γ : Subgroup SL(2, ℝ)} {V : Set ℍ}
    {J : OrbitSurface Γ → ℝ} {α : Type*} {p : α → ℍ} {r : α → ℝ}
    {a b c d : ℝ} (Q : ActualNestedGreenEndCutoffs Γ V J p r a b c d) (hp : V ⊆ range p) :
    (∀ q, ‖Q.kappa q‖ ≤ 1) ∧ ∀ q, ‖Q.outer q‖ ≤ 1 :=
  ⟨norm_le_one_actual_green_cutoff_of_complete_readout Γ V p hp r a b Q.kappa
      Q.supportKappa Q.kappaReadout,
   norm_le_one_actual_green_cutoff_of_complete_readout Γ V p hp r c d Q.outer
      Q.supportOuter Q.outerReadout⟩

end WP.V5.Spectral.SchulzeExact

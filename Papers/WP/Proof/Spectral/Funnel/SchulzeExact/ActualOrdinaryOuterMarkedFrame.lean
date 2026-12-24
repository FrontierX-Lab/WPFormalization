import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOrdinaryOuterGreenCutoffs
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCompleteStableEndCutoff

/-! Smooth outer cutoffs on the original ordinary cusps have exact
readouts in the fixed moving primitive frames used by the end kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

/-- Exact physical cutoff values in the genuine ordinary moving frame
also determine the same values in the original class-selected frame. -/
theorem actual_true_class_readout_of_ordinary_complete_cutoff (s : ℝ≥0) (i : Fin 2)
    (d : ℝ) (hd : 0 < d) (χ : OrbitSurface (sourceGroup s) → ℝ) (f : ℝ → ℝ) :
    let Γ := sourceGroup s
    let α := originalOrdinaryCuspPrimitive s i
    let P := originalOrdinaryCuspFrame s i
    let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) α
    (∀ y : ℍ, actualGreenEndCutoffLift (displacementRegion α.val d) χ (P • y) = f y.im) →
    ∀ x ∈ displacementRegion (cuspClassPrimitive Γ c).val d,
      χ (OrbitSurface.projection Γ x) = f (((classUnitFrame Γ c)⁻¹ • x).im) := by
  intro Γ α P c hχ x hx
  obtain ⟨g,σ,_,hRead⟩ := original_ordinary_cusp_frame_class_readout s i
  let Q := (g : SL(2, ℝ)) * classUnitFrame Γ c
  let y : ℍ := P⁻¹ • ((g : SL(2, ℝ)) • x)
  have hy : y.im = ((classUnitFrame Γ c)⁻¹ • x).im := by
    have h := (hRead ((g : SL(2, ℝ)) • x)).1
    change (Q⁻¹ • ((g : SL(2, ℝ)) • x)).im = y.im at h
    simpa only [Q,mul_inv_rev,mul_smul,inv_smul_smul] using h.symm
  have hyV : P • y ∈ displacementRegion α.val d := by
    rw [mem_displacementRegion_iff_actual_height P α.val 1 d hd
      (Or.inl (original_ordinary_cusp_frame_period_one s i)) _,inv_smul_smul]
    simp only [actualHorocycleHeight,abs_one]
    simpa only [hy,uniformHeight] using (classUnitFrame_displacement_iff Γ c x d hd).mp hx
  have h := hχ y
  rw [actualGreenEndCutoffLift,indicator_of_mem hyV,hy] at h
  change χ (OrbitSurface.projection Γ (P • y)) = _ at h
  rw [show P • y = (g : SL(2, ℝ)) • x from smul_inv_smul _ _,
    show (g : SL(2, ℝ)) • x = g • x from rfl,OrbitSurface.projection_smul Γ g x] at h
  exact h

/-- These fixed ordinary near-pinching levels make the first outer
transition's reciprocal height more than twice the inner support bound. -/
theorem actual_ordinary_near_pinching_outer_depth :
    2 * (uniformHeight (1 / 64))⁻¹ < (uniformHeight (1 / 16))⁻¹ := by
  simp only [uniformHeight,one_div,inv_inv]
  have h₀ : 0 ≤ Real.sinh (1 / 64) := Real.sinh_nonneg_iff.mpr (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left (Real.one_le_cosh (1 / 64)) h₀
  have h₂ := Real.sinh_two_mul (1 / 64)
  rw [show (2 : ℝ) * (1 / 64) = 1 / 32 by norm_num] at h₂
  have h₃ : Real.sinh (1 / 32) < Real.sinh (1 / 16) :=
    Real.sinh_lt_sinh.mpr (by norm_num)
  linarith only [h₁,h₂,h₃]

end WP.V5.Spectral.SchulzeExact

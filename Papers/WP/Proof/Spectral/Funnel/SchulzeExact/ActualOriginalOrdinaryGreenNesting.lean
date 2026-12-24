import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNestedGreenEndCutoffs
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOrdinaryOuterMarkedFrame

/-! The two original ordinary ends have a fixed nested cutoff pair in
their actual moving primitive frames throughout both kinds of windows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane NNReal ContDiff

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The quotient image of the original primitive cusp agrees with its
normalization by the actual class-selected representative. -/
theorem actual_original_ordinary_green_region (s : ℝ≥0) (i : Fin 2) (d : ℝ) :
    let Γ := sourceGroup s
    let α := originalOrdinaryCuspPrimitive s i
    let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) α
    cuspClassRegionAt Γ d c = OrbitSurface.projection Γ '' displacementRegion α.val d := by
  intro Γ α c
  rw [cuspClassRegionAt_representative]
  let β := cuspClassPrimitive Γ c
  have h : (Quotient.mk (parabolicCuspSetoid Γ) α : ParabolicCuspClass Γ) =
      Quotient.mk (parabolicCuspSetoid Γ) β := (Quotient.out_eq c).symm
  exact (cuspRegion_eq_of_conjugate_or_inverse Γ d α.val β.val
    ((parabolicCuspClass_eq_iff Γ α β).mp h)).symm

/-- The fixed ordinary cusp transition satisfies the strict reciprocal
height gap needed even when the marked waist is away from zero. -/
theorem actual_ordinary_outer_reciprocal_gap (m : ℝ) (hm : m ≤ 1 / 16) :
    2 * (uniformHeight m)⁻¹ < (uniformHeight (5 / 32))⁻¹ := by
  simp only [uniformHeight,one_div,inv_inv]
  have h₀ : 0 ≤ Real.sinh (1 / 16) := Real.sinh_nonneg_iff.mpr (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left (Real.one_le_cosh (1 / 16)) h₀
  have h₂ := Real.sinh_two_mul (1 / 16)
  rw [show (2 : ℝ) * (1 / 16) = 1 / 8 by norm_num] at h₂
  have h₃ : Real.sinh (1 / 8) < Real.sinh (5 / 32) := Real.sinh_lt_sinh.mpr (by norm_num)
  have h₄ := Real.sinh_le_sinh.mpr hm
  linarith only [h₁,h₂,h₃,h₄]

/-- The common ordinary inner support is within the model's
unit reciprocal-height comparison range. -/
theorem actual_ordinary_inner_reciprocal_le_one (m : ℝ) (hm : m ≤ 1 / 16) :
    (uniformHeight m)⁻¹ ≤ 1 := by
  simp only [uniformHeight,one_div,inv_inv]
  have h₁ := Real.sinh_le_sinh.mpr hm
  simp only [Real.sinh_eq] at h₁ ⊢
  have h₂ := Real.exp_bound_div_one_sub_of_interval
    (by norm_num : 0 ≤ (1 / 16 : ℝ)) (by norm_num)
  have h₃ := Real.add_one_le_exp (-(1 / 16) : ℝ)
  norm_num at h₂ h₃
  linarith only [h₁,h₂,h₃]

/-- The ordinary outer pair in the exact original moving width-one frame. -/
abbrev ActualOrdinaryGreenNesting (s : ℝ≥0) (i : Fin 2) (J : OrbitSurface (sourceGroup s) → ℝ) :=
  ActualNestedGreenEndCutoffs (sourceGroup s)
    (displacementRegion (originalOrdinaryCuspPrimitive s i).val (1 / 4)) J
    (fun y : ℍ => originalOrdinaryCuspFrame s i • y) (fun y => y.im)
    (uniformHeight (3 / 16)) (uniformHeight (5 / 32))
    (uniformHeight (7 / 32)) (uniformHeight (13 / 64))

private theorem height_strict {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    uniformHeight v < uniformHeight u := by
  unfold uniformHeight
  exact one_div_lt_one_div_of_lt (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hu))
    (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr huv) (by norm_num))

/-- A true ordinary cusp observer extends to the two fixed, separated
outer cutoffs in the same original period and on the same original end. -/
theorem exists_actual_fixed_ordinary_green_nesting (s : ℝ≥0) (i : Fin 2)
    (e m : ℝ) (he : 0 < e) (hem : e < m) (hm : m ≤ 1 / 16)
    (J : OrbitSurface (sourceGroup s) → ℝ) :
    let Γ := sourceGroup s
    let V := displacementRegion (originalOrdinaryCuspPrimitive s i).val (1 / 4)
    let P := originalOrdinaryCuspFrame s i
    tsupport J ⊆ OrbitSurface.projection Γ '' V →
    (∀ y : ℍ, actualGreenEndCutoffLift V J (P • y) =
      physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) y.im) →
    Nonempty (ActualOrdinaryGreenNesting s i J) := by
  intro Γ V P hJ hRead
  let c : ParabolicCuspClass Γ :=
    Quotient.mk (parabolicCuspSetoid Γ) (originalOrdinaryCuspPrimitive s i)
  have hRegion : cuspClassRegionAt Γ (1 / 4) c = OrbitSurface.projection Γ '' V :=
    actual_original_ordinary_green_region s i (1/4)
  obtain ⟨κ,X,⟨hκ,hκSupp,hκSmooth,hκRead⟩,⟨hX,hXSupp,hXSmooth,hXRead⟩,hJκ,hκX⟩ :=
    exists_actual_nested_ordinary_green_cutoffs Γ c (1 / 4) e m (5 / 32) (3 / 16) (13 / 64) (7 / 32)
      he hem (hm.trans_lt (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl J (hRegion.symm ▸ hJ)
      (actual_true_class_readout_of_ordinary_complete_cutoff s i (1/4) (by norm_num) J _ hRead)
  refine ⟨⟨κ,X,hκ,hX,hκSupp.trans hRegion.subset,hXSupp.trans hRegion.subset,hκSmooth,hXSmooth,
    hJκ,hκX,?_,?_⟩⟩
  · apply fun y => actual_ordinary_green_cutoff_complete_stable_height s i (1/4) (by norm_num)
      κ _ y hκRead ?_
    intro b hb
    exact (physical_end_cutoffs_left (height_strict (by norm_num) (by norm_num))
      (hb.trans (height_strict (by norm_num) (by norm_num)).le)).1
  · apply fun y => actual_ordinary_green_cutoff_complete_stable_height s i (1/4) (by norm_num)
      X _ y hXRead ?_
    intro b hb
    exact (physical_end_cutoffs_left (height_strict (by norm_num) (by norm_num))
      (hb.trans (height_strict (by norm_num) (by norm_num)).le)).1

end WP.V5.Spectral.SchulzeExact

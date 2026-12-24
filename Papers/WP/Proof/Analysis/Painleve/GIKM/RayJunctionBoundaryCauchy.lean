import Papers.WP.Proof.Analysis.Painleve.GIKM.HalfRayBoundaryCauchy

/-! Boundary operators on a finite family of distinct outward rays. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex
open scoped BigOperators

private lemma norm_cauchyFactor : ‖cauchyFactor‖ = 2 * Real.pi := by
  rw [cauchyFactor, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num

variable {ι : Type*} [DecidableEq ι]

private def junctionCrossTerm (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (i j : ι) : CauchyHalfRayL2 →L[ℂ] CauchyHalfRayL2 :=
  if h : i = j then 0 else
    (-(dir j) / cauchyFactor) • crossRayCauchyOperator (hDir i) (hDir j)
      (fun hEq => h (hDistinct hEq))

private lemma norm_junctionCrossTerm_apply_le (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (i j : ι) (f : CauchyHalfRayL2) :
    ‖junctionCrossTerm dir hDir hDistinct i j f‖ ≤ ‖dir i - dir j‖⁻¹ * ‖f‖ := by
  by_cases h : i = j
  · subst j
    simp [junctionCrossTerm]
  · have hDirNe : dir i ≠ dir j := fun e => h (hDistinct e)
    have hPos : 0 < ‖dir i - dir j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hDirNe)
    rw [junctionCrossTerm, dite_eq_right h, smul_apply, norm_smul,
      norm_div, norm_neg, hDir j, norm_cauchyFactor]
    calc
      _ ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi / ‖dir i - dir j‖) * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.le_opNorm _ f).trans
            (mul_le_mul_of_nonneg_right (norm_crossRayCauchyOperator_le
              (hDir i) (hDir j) hDirNe) (norm_nonneg f))) (by positivity)
      _ = _ := by field_simp [Real.pi_ne_zero, hPos.ne']

variable [Fintype ι]

private def junctionCross (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (f : ι → CauchyHalfRayL2) : ι → CauchyHalfRayL2 :=
  fun i => ∑ j, junctionCrossTerm dir hDir hDistinct i j (f j)

/-- Upper boundary values with the original outward ray orientations. -/
def upperJunctionCauchyProjection (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (f : ι → CauchyHalfRayL2) : ι → CauchyHalfRayL2 :=
  fun i => upperHalfRayCauchyProjection (f i) + junctionCross dir hDir hDistinct f i

/-- Lower boundary values with the original outward ray orientations. -/
def lowerJunctionCauchyProjection (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (f : ι → CauchyHalfRayL2) : ι → CauchyHalfRayL2 :=
  fun i => lowerHalfRayCauchyProjection (f i) + junctionCross dir hDir hDistinct f i

/-- The nonincident contributions agree on both sides, giving the
exact oriented jump for the full junction. -/
theorem upper_sub_lowerJunctionCauchyProjection (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (f : ι → CauchyHalfRayL2) :
    upperJunctionCauchyProjection dir hDir hDistinct f -
      lowerJunctionCauchyProjection dir hDir hDistinct f = f := by
  funext i
  change (upperHalfRayCauchyProjection (f i) + junctionCross dir hDir hDistinct f i) -
      (lowerHalfRayCauchyProjection (f i) + junctionCross dir hDir hDistinct f i) = f i
  rw [add_sub_add_right_eq_sub, upper_sub_lowerHalfRayCauchyProjection]

/-- An explicit norm bound on the lower boundary operator for the whole junction. -/
theorem norm_lowerJunctionCauchyProjection_le (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (f : ι → CauchyHalfRayL2)
    {M : ℝ} (hM : 0 ≤ M) (hRows : ∀ i, 1 + ∑ j, ‖dir i - dir j‖⁻¹ ≤ M) :
    ‖lowerJunctionCauchyProjection dir hDir hDistinct f‖ ≤ M * ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg f))).mpr
  intro i
  have hCross : ‖junctionCross dir hDir hDistinct f i‖ ≤
      (∑ j, ‖dir i - dir j‖⁻¹) * ‖f‖ := calc
    _ ≤ ∑ j, ‖junctionCrossTerm dir hDir hDistinct i j (f j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖dir i - dir j‖⁻¹ * ‖f‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (norm_junctionCrossTerm_apply_le dir hDir hDistinct i j (f j)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm f j) (by positivity))
    _ = _ := by rw [Finset.sum_mul]
  calc
    _ ≤ ‖lowerHalfRayCauchyProjection (f i)‖ + ‖junctionCross dir hDir hDistinct f i‖ :=
      norm_add_le _ _
    _ ≤ ‖f‖ + (∑ j, ‖dir i - dir j‖⁻¹) * ‖f‖ :=
      add_le_add ((norm_lowerHalfRayCauchyProjection_le _).trans (norm_le_pi_norm f i)) hCross
    _ = (1 + ∑ j, ‖dir i - dir j‖⁻¹) * ‖f‖ := by rw [add_mul, one_mul]
    _ ≤ M * ‖f‖ := mul_le_mul_of_nonneg_right (hRows i) (norm_nonneg f)

theorem lowerJunctionCauchyProjection_sub (dir : ι → ℂ) (hDir : ∀ i, ‖dir i‖ = 1)
    (hDistinct : Function.Injective dir) (f g : ι → CauchyHalfRayL2) :
    lowerJunctionCauchyProjection dir hDir hDistinct (f - g) =
      lowerJunctionCauchyProjection dir hDir hDistinct f -
        lowerJunctionCauchyProjection dir hDir hDistinct g := by
  funext i
  simp only [lowerJunctionCauchyProjection, junctionCross, Pi.sub_apply,
    lowerHalfRayCauchyProjection_sub, map_sub, Finset.sum_sub_distrib]
  abel

end WP.Analysis.PainleveCauchyActual

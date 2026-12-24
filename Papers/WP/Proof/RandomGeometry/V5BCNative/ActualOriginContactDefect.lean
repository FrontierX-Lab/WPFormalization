import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCofiniteNullSupport
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Polynomial contact defects use the lower rows of the original physical deck frames. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups Matrix
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- The four simultaneous origin-contact data in affine form, after clearing the positive
horocycle denominator. The matrix uses the original physical site frames. -/
def actualOriginFourContactMatrix (M : Fin 4 → SL(2, ℝ)) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i => ![(M i 1 0)^2, M i 1 0 * M i 1 1, (M i 1 1)^2, 1]

/-- The chart defect vanishes when four original site horocycles have a common affine roof. -/
def actualOriginFourContactDefect (M : Fin 4 → SL(2, ℝ)) : ℝ :=
  (actualOriginFourContactMatrix M).det

private theorem physical_site_row_norm_pos (M : SL(2, ℝ)) :
    0 < (M 1 0)^2 + (M 1 1)^2 := by
  by_contra! h
  have hc : M 1 0 = 0 := by nlinarith only [h,sq_nonneg (M 1 1)]
  have hd : M 1 1 = 0 := by nlinarith only [h,sq_nonneg (M 1 0)]
  have he := M.det_coe
  rw [Matrix.det_fin_two] at he
  change M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 at he
  simp [hc,hd] at he

/-- Contact with the literal affine ambient roof is the equation of a quadratic form in
one physical site's actual lower row. No distance or WP coordinate was replaced. -/
theorem actual_origin_site_affine_contact_iff (M : SL(2, ℝ)) (a b c : ℝ) :
    originKleinDecoration M = a + b * (originKleinPole M).re + c * (originKleinPole M).im ↔
      2 = (a-c) * (M 1 0)^2 - 2*b * (M 1 0) * (M 1 1) + (a+c) * (M 1 1)^2 := by
  let d := (M 1 0)^2 + (M 1 1)^2
  have hd : d ≠ 0 := (physical_site_row_norm_pos M).ne'
  change 2 / d = a + b * (-2 * M 1 0 * M 1 1 / d) +
    c * (((M 1 1)^2 - (M 1 0)^2) / d) ↔ _
  rw [div_eq_iff hd]
  have he : (a + b * (-2 * M 1 0 * M 1 1 / d) +
      c * ((M 1 1)^2 - (M 1 0)^2) / d) * d =
      (a-c) * (M 1 0)^2 - 2*b * (M 1 0) * (M 1 1) + (a+c) * (M 1 1)^2 := by
    field_simp [hd]
    dsimp only [d]
    ring
  rw [←he]
  ring_nf

/-- Four contacts of a single original affine roof force its actual (denominator-free)
physical lower-row defect to vanish. -/
theorem actual_origin_four_contact_defect_eq_zero (M : Fin 4 → SL(2, ℝ)) (a b c : ℝ)
    (h : ∀ i, originKleinDecoration (M i) =
      a + b * (originKleinPole (M i)).re + c * (originKleinPole (M i)).im) :
    actualOriginFourContactDefect M = 0 := by
  let v : Fin 4 → ℝ := ![a-c,-2*b,a+c,-2]
  have hv : actualOriginFourContactMatrix M *ᵥ v = 0 := by
    funext i
    have hi := (actual_origin_site_affine_contact_iff (M i) a b c).mp (h i)
    simp only [Matrix.mulVec,actualOriginFourContactMatrix,dotProduct,Fin.sum_univ_four,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,v,
      Pi.zero_apply]
    change (M i 1 0)^2 * (a-c) + (M i 1 0 * M i 1 1) * (-2*b) +
      (M i 1 1)^2 * (a+c) + 1 * (-2) = 0
    linarith only [hi]
  unfold actualOriginFourContactDefect
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hv (i := (3 : Fin 4))
  apply mem_nonZeroDivisors_of_ne_zero
  norm_num [v]

/-- The defect reads actual projective cusp data, so it is independent of the sign of
any of the four individual SL representatives. -/
theorem actual_origin_four_contact_defect_sign_invariant (M N : Fin 4 → SL(2, ℝ))
    (h : ∀ i, N i = M i ∨ N i = -M i) :
    actualOriginFourContactDefect N = actualOriginFourContactDefect M := by
  unfold actualOriginFourContactDefect
  congr 1
  ext i j
  rcases h i with e | e
  · simp [actualOriginFourContactMatrix,e]
  · fin_cases j <;> simp [actualOriginFourContactMatrix,e]

end WP.V5.Brownian.BC

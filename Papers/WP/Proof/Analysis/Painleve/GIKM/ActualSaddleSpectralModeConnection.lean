import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleExactSpectralModes

/-! The exact connection coefficient in the original shifted spectral eigenbasis. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveInfinityActual PainleveKapaevActual

/-- The original model derivative is explicit off its simple turning point. -/
theorem saddleSpectralModelEigenvalue_hasDerivAt (a : ℝ) {z : ℂ}
    (hz : z + 2 * a ∈ slitPlane) :
    HasDerivAt (saddleSpectralModelEigenvalue a)
      (2 * branchRoot (z + 2 * a) + (z - a) / branchRoot (z + 2 * a)) z := by
  let u := branchRoot (z + 2 * a)
  have hu : u ≠ 0 := branchRoot_ne_zero (slitPlane_ne_zero hz)
  have hzShift : HasDerivAt (fun w : ℂ => w + 2 * a) 1 z :=
    (hasDerivAt_id z).add_const _
  have hRoot : HasDerivAt (fun w : ℂ => branchRoot (w + 2 * a)) (1 / (2 * u)) z := by
    simpa only [Function.comp_def, mul_one] using (branchRoot_hasDerivAt hz).comp z hzShift
  have hLin : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const _
  have hFn : (fun w : ℂ => 2 * ((w - a) * branchRoot (w + 2 * a))) =
      saddleSpectralModelEigenvalue a := by
    funext w
    unfold saddleSpectralModelEigenvalue
    ring
  rw [← hFn]
  apply ((hLin.mul hRoot).const_mul 2).congr_deriv
  change 2 * (1 * u + (z - a) * (1 / (2 * u))) = 2 * u + (z - a) / u
  field_simp [hu]

/-- Away from the two branch loci the exact root has the derivative of the original discriminant. -/
theorem actualSaddleSpectralEigenvalue_hasDerivAt (k : ℤ) (a : ℝ) {z : ℂ}
    (hz : z + 2 * a ∈ slitPlane) (hd : saddleSpectralModelEigenvalue a z ≠ 0)
    (hs : 1 + saddleSpectralDiscriminantError k a / (saddleSpectralModelEigenvalue a z) ^ 2 ∈
      slitPlane) :
    let d := saddleSpectralModelEigenvalue a
    let m := actualSaddleSpectralEigenvalue k a
    HasDerivAt m (d z * deriv d z / m z) z := by
  let e := saddleSpectralDiscriminantError k a
  let d := saddleSpectralModelEigenvalue a
  let m := actualSaddleSpectralEigenvalue k a
  let S := fun w => 1 + e / (d w) ^ 2
  have hD := saddleSpectralModelEigenvalue_hasDerivAt a hz
  have hMd : DifferentiableAt ℂ m z := by
    have hS : DifferentiableAt ℂ S z :=
      ((differentiableAt_const e).div (hD.differentiableAt.pow 2) (pow_ne_zero 2 hd)).const_add 1
    have hRoot := (branchRoot_hasDerivAt hs).differentiableAt.comp z hS
    exact hD.differentiableAt.mul hRoot
  have hm : m z ≠ 0 := mul_ne_zero hd (branchRoot_ne_zero (slitPlane_ne_zero hs))
  have hSq : (fun w => m w ^ 2) =ᶠ[nhds z] fun w => d w ^ 2 + e := by
    filter_upwards [hD.continuousAt.eventually_ne hd] with w hw
    change (d w * branchRoot (1 + e / d w ^ 2)) ^ 2 = _
    rw [mul_pow, branchRoot_sq, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hw)]
  have h1 := (hMd.hasDerivAt.pow 2).congr_of_eventuallyEq hSq.symm
  have h2 := (hD.differentiableAt.hasDerivAt.pow 2).add_const e
  have hE := h1.unique h2
  apply hMd.hasDerivAt.congr_deriv
  apply (eq_div_iff hm).mpr
  change 2 * m z ^ 1 * deriv m z = 2 * d z ^ 1 * deriv d z at hE
  rw [pow_one, pow_one] at hE
  linear_combination hE / 2

/-- The exact matrix connecting the divided eigenvectors and their derivatives. -/
def saddleSpectralModeConnection (s f g f' g' : ℂ) : Mat2 :=
  s • (1 : Mat2) + (f + g)⁻¹ • !![f', g'; f', g']

/-- For the ordered shifted eigenvectors the raw logarithmic derivative is an exact matrix. -/
theorem saddleSpectralModeFrame_mul_connection (s f g f' g' : ℂ) (h : f + g ≠ 0) :
    (!![f, g; 1, -1] : Mat2) * saddleSpectralModeConnection s f g f' g' =
      s • (!![f, g; 1, -1] : Mat2) + !![f', g'; 0, 0] := by
  unfold saddleSpectralModeConnection
  rw [mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul] <;> field_simp [h]

end WP.Analysis.PainleveKapaevSaddleActual

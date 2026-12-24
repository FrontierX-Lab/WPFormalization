import Papers.WP.Proof.Analysis.Painleve.GIKM.CircleCauchyIntegral
import Papers.WP.Proof.Analysis.Painleve.GIKM.RealLineCauchyFourier

/-! The circle Cauchy kernels in their original physical spectral variable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open Complex AddCircle MeasureTheory

/-- Positive angular orientation on a physical circle. -/
def circleCauchyPoint (z : ℂ) (R : ℝ) (x : AddCircle (1 : ℝ)) : ℂ :=
  z + (R : ℂ) * fourier 1 x

private lemma fourier_one_mul_inv (x : AddCircle (1 : ℝ)) : fourier 1 x * fourier (-1) x = 1 := by
  rw [← fourier_add, add_neg_cancel, fourier_zero]

/-- The physical circle derivative has exactly the normalized Cauchy factor. -/
theorem circleCauchyPoint_hasDerivAt (z : ℂ) (R t : ℝ) :
    HasDerivAt (fun s : ℝ => circleCauchyPoint z R (s : AddCircle (1 : ℝ)))
      (cauchyFactor * (circleCauchyPoint z R (t : AddCircle (1 : ℝ)) - z)) t := by
  have h (s : ℝ) : fourier 1 (s : AddCircle (1 : ℝ)) = exp (cauchyFactor * (s : ℂ)) := by
    rw [fourier_coe_apply]
    congr 1
    unfold cauchyFactor
    norm_num
  have hC : HasDerivAt (fun s : ℂ => exp (cauchyFactor * s))
      (exp (cauchyFactor * (t : ℂ)) * cauchyFactor) (t : ℂ) := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id (t : ℂ)).const_mul cauchyFactor).cexp)
  have hF := hC.comp_ofReal
  have hFun : (fun s : ℝ => circleCauchyPoint z R (s : AddCircle (1 : ℝ))) =
      fun s : ℝ => z + (R : ℂ) * exp (cauchyFactor * (s : ℂ)) := by
    funext s
    rw [circleCauchyPoint, h]
  rw [hFun, circleCauchyPoint, add_sub_cancel_left, h]
  apply ((hF.const_mul (R : ℂ)).const_add z).congr_deriv
  ring

private lemma circleKernel_eq_physical_fraction (z : ℂ) {R : ℝ} (hR : 0 < R) (s : ℝ)
    (x y : AddCircle (1 : ℝ)) :
    insideCircleKernel s x y =
      (circleCauchyPoint z R y - z) /
      (circleCauchyPoint z R y - circleCauchyPoint z (R * s) x) := by
  let W := fourier 1 y
  let Wi := fourier (-1) y
  let X := fourier 1 x
  have hWWi : W * Wi = 1 := fourier_one_mul_inv y
  have hW : W ≠ 0 := by
    intro h
    rw [h, zero_mul] at hWWi
    exact zero_ne_one hWWi
  have hRW : (R : ℂ) * W ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hR.ne') hW
  have hFactor : (R : ℂ) * W - ((R * s : ℝ) : ℂ) * X =
      ((R : ℂ) * W) * (1 - (s : ℂ) * X * Wi) := by
    rw [ofReal_mul, mul_sub, mul_one]
    have h : (R : ℂ) * s * X = ((R : ℂ) * W) * ((s : ℂ) * X * Wi) := calc
      _ = (R : ℂ) * s * X * (W * Wi) := by rw [hWWi, mul_one]
      _ = _ := by ring
    rw [h]
  change (1 - (s : ℂ) * X * Wi)⁻¹ =
    (z + (R : ℂ) * W - z) / ((z + (R : ℂ) * W) - (z + ((R * s : ℝ) : ℂ) * X))
  rw [add_sub_cancel_left, add_sub_add_left_eq_sub, hFactor, div_eq_mul_inv, mul_inv,
    ← mul_assoc, mul_inv_cancel₀ hRW, one_mul]

/-- The interior normalized angular kernel is the literal physical Cauchy ratio. -/
theorem insideCircleKernel_eq_physical_fraction (z : ℂ) {R : ℝ} (hR : 0 < R) (r : ℝ)
    (x y : AddCircle (1 : ℝ)) :
    insideCircleKernel r x y =
      (circleCauchyPoint z R y - z) / (circleCauchyPoint z R y - circleCauchyPoint z (R * r) x) :=
  circleKernel_eq_physical_fraction z hR r x y

/-- The reciprocal exterior angular kernel is the literal physical Cauchy ratio. -/
theorem outsideCircleKernel_eq_physical_fraction (z : ℂ) {R : ℝ} (hR : 0 < R) (r : ℝ)
    (x y : AddCircle (1 : ℝ)) :
    outsideCircleKernel r x y =
      (circleCauchyPoint z R y - z) /
      (circleCauchyPoint z R y - circleCauchyPoint z (R / r) x) := by
  have h : outsideCircleKernel r x y = insideCircleKernel r⁻¹ x y := by
    unfold outsideCircleKernel insideCircleKernel
    rw [Complex.ofReal_inv]
  rw [h, div_eq_mul_inv]
  exact circleKernel_eq_physical_fraction z hR r⁻¹ x y

end WP.Analysis.PainleveCauchyActual

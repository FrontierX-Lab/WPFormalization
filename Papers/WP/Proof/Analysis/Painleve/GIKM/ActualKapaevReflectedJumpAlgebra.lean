import Papers.WP.Proof.Analysis.Painleve.GIKM.ContourMatrixJumpReadout
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevResidualReflectionMatrices

/-! The normalized small-norm equation transforms by the exact orientation of each contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix MeasureTheory PainleveCauchyActual PainleveKapaevActual
open scoped ComplexConjugate NNReal

/-- The actual pointwise matrix represented by the original contour L² densities. -/
def contourDensityMatrixAt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ContourMatrixDensity μ) (t : X) : Mat2 :=
  Matrix.of fun i j => f i j t

theorem contour_density_equation_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f u w : ContourMatrixDensity μ} {q : ℝ≥0}
    (hw : ∀ i j, ∀ᵐ t ∂μ, ‖w i j t‖ ≤ q) (hf : f = w + mulContourMatrixJump u w hw) :
    ∀ᵐ t ∂μ, contourDensityMatrixAt f t =
      (1 + contourDensityMatrixAt u t) * contourDensityMatrixAt w t := by
  have h (i j : Fin 2) : ∀ᵐ t ∂μ, f i j t =
      ((1 + contourDensityMatrixAt u t) * contourDensityMatrixAt w t) i j := by
    filter_upwards [Lp.coeFn_add (w i j) (mulContourMatrixJump u w hw i j),
      mulContourMatrixJump_ae u w hw i j] with t hAdd hMul
    conv_lhs => rw [hf]
    change (w i j + mulContourMatrixJump u w hw i j) t = _
    rw [hAdd, Pi.add_apply, hMul, add_mul, one_mul]
    rfl
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with t ht
  ext i j
  exact ht i j

theorem contour_density_equation_of_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f u w : ContourMatrixDensity μ} {q : ℝ≥0}
    (hw : ∀ i j, ∀ᵐ t ∂μ, ‖w i j t‖ ≤ q)
    (hf : ∀ᵐ t ∂μ, contourDensityMatrixAt f t =
      (1 + contourDensityMatrixAt u t) * contourDensityMatrixAt w t) :
    f = w + mulContourMatrixJump u w hw := by
  apply contourMatrixDensity_eq_add_jump_of_phase f u w hw (fun _ => 1)
    (Eventually.of_forall fun _ => one_ne_zero)
  filter_upwards [hf] with t ht
  intro i j
  simpa only [one_mul, one_smul, contourDensityMatrixAt, Matrix.of_apply] using
    congrArg (fun T : Mat2 => T i j) ht

theorem contour_density_matrix_reflect_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : ContourMatrixDensity μ} {e : X → X} (b : ℂ)
    (h : ∀ i j, ∀ᵐ t ∂μ, g i j t = b * conj (f i j (e t))) :
    ∀ᵐ t ∂μ, contourDensityMatrixAt g t = b • (contourDensityMatrixAt f (e t)).map conj := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with t ht
  ext i j
  exact ht i j

theorem contour_same_orientation_reflection {F U W : Mat2}
    (hf : F = (1 + U) * W) :
    F.map conj = (1 + U.map conj) * W.map conj := by
  have hOne : (1 : Mat2).map conj = 1 := Matrix.map_one conj (map_zero _) (map_one _)
  have hAdd : ((1 : Mat2) + U).map conj = (1 : Mat2).map conj + U.map conj := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, map_add]
  rw [hf, Matrix.map_mul (f := conj), hAdd, hOne]

/-- Reversing the normal trace changes the sign of the jump. The original square-zero physical
jump cancels the added upper trace term, including its exact half phase. -/
theorem contour_reversed_normal_reflection {F Uminus Uplus W : Mat2} {phase : ℂ}
    (hf : F = (1 + Uminus) * W) (hTrace : Uplus - Uminus = phase • F)
    (hW : W * W = 0) :
    -(F.map conj) = (1 + Uplus.map conj) * (-(W.map conj)) := by
  have hPlus : Uplus = Uminus + phase • F := (sub_eq_iff_eq_add.mp hTrace).trans (add_comm _ _)
  have hFW : F * W = 0 := by rw [hf, mul_assoc, hW, mul_zero]
  have hF : F = (1 + Uplus) * W := by
    rw [hPlus, ← add_assoc, add_mul, Matrix.smul_mul, hFW, smul_zero, add_zero]
    exact hf
  rw [contour_same_orientation_reflection hF, Matrix.mul_neg]


theorem contour_density_sub_eq_phase_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v u f : ContourMatrixDensity μ} (phase : X → ℂ)
    (h : ∀ i j, ∀ᵐ t ∂μ, (v i j - u i j) t = phase t * f i j t) :
    ∀ᵐ t ∂μ, contourDensityMatrixAt v t - contourDensityMatrixAt u t =
      phase t • contourDensityMatrixAt f t := by
  have hh (i j : Fin 2) : ∀ᵐ t ∂μ, v i j t - u i j t = phase t * f i j t := by
    filter_upwards [Lp.coeFn_sub (v i j) (u i j), h i j] with t hSub ht
    simpa only [hSub, Pi.sub_apply] using ht
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with t ht
  ext i j
  exact ht i j

theorem contour_density_same_orientation_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f u w g v z : ContourMatrixDensity μ} {e : X → X} (he : MeasurePreserving e μ μ)
    (hOrig : ∀ᵐ t ∂μ, contourDensityMatrixAt f t =
      (1 + contourDensityMatrixAt u t) * contourDensityMatrixAt w t)
    (hg : ∀ i j, ∀ᵐ t ∂μ, g i j t = conj (f i j (e t)))
    (hv : ∀ i j, ∀ᵐ t ∂μ, v i j t = conj (u i j (e t)))
    (hz : ∀ i j, ∀ᵐ t ∂μ, z i j t = conj (w i j (e t))) :
    ∀ᵐ t ∂μ, contourDensityMatrixAt g t =
      (1 + contourDensityMatrixAt v t) * contourDensityMatrixAt z t := by
  have hG := contour_density_matrix_reflect_ae (e := e) 1 (fun i j => by simpa using hg i j)
  have hV := contour_density_matrix_reflect_ae (e := e) 1 (fun i j => by simpa using hv i j)
  have hZ := contour_density_matrix_reflect_ae (e := e) 1 (fun i j => by simpa using hz i j)
  filter_upwards [he.quasiMeasurePreserving.ae hOrig, hG, hV, hZ] with t hF hG hV hZ
  rw [hG, hV, hZ]
  simpa only [one_smul] using contour_same_orientation_reflection hF

theorem contour_density_reversed_normal_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f lower upper w g v z : ContourMatrixDensity μ} {phase : X → ℂ}
    (hOrig : ∀ᵐ t ∂μ, contourDensityMatrixAt f t =
      (1 + contourDensityMatrixAt lower t) * contourDensityMatrixAt w t)
    (hTrace : ∀ᵐ t ∂μ, contourDensityMatrixAt upper t - contourDensityMatrixAt lower t =
      phase t • contourDensityMatrixAt f t)
    (hNil : ∀ᵐ t ∂μ, contourDensityMatrixAt w t * contourDensityMatrixAt w t = 0)
    (hg : ∀ i j, ∀ᵐ t ∂μ, g i j t = -conj (f i j t))
    (hv : ∀ i j, ∀ᵐ t ∂μ, v i j t = conj (upper i j t))
    (hz : ∀ i j, ∀ᵐ t ∂μ, z i j t = -conj (w i j t)) :
    ∀ᵐ t ∂μ, contourDensityMatrixAt g t =
      (1 + contourDensityMatrixAt v t) * contourDensityMatrixAt z t := by
  have hG := contour_density_matrix_reflect_ae (e := id) (-1)
    (fun i j => by simpa only [id_eq, neg_one_mul] using hg i j)
  have hV := contour_density_matrix_reflect_ae (e := id) 1
    (fun i j => by simpa only [id_eq, one_mul] using hv i j)
  have hZ := contour_density_matrix_reflect_ae (e := id) (-1)
    (fun i j => by simpa only [id_eq, neg_one_mul] using hz i j)
  filter_upwards [hOrig, hTrace, hNil, hG, hV, hZ] with t hF hT hN hG hV hZ
  rw [hG, hV, hZ]
  simpa only [id_eq, one_smul, neg_one_smul] using contour_reversed_normal_reflection hF hT hN

end WP.Analysis.PainleveKapaevSaddleActual

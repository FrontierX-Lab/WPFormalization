import Papers.WP.Proof.Geometry.FubiniStudyConnection
import Papers.WP.Proof.Geometry.FubiniStudyDensity

noncomputable section
namespace WP.Geometry.FubiniStudy
open Complex ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff ComplexConjugate

lemma connectionForm_evaluated_hasFDerivAt (z : ℂ) (v : Fin 1 → ℂ) :
    HasFDerivAt (fun w => connectionForm w v)
      (v 0 • (((1+z*conj z)^2)⁻¹ •
        ((conj z)^2 • ContinuousLinearMap.id ℝ ℂ-(Complex.conjCLE:ℂ→L[ℝ]ℂ)))) z :=
  (connectionCoeff_hasFDerivAt z).mul_const (v 0)

/-- Actual exterior derivative of the connection 1-form. -/
lemma extDeriv_connectionForm (z : ℂ) (v : Fin 2 → ℂ) :
    extDeriv connectionForm z v =
      (v 0*conj (v 1)-v 1*conj (v 0))/(denominator z:ℂ)^2 := by
  rw [extDeriv_apply (connectionForm_contDiff.differentiable (by simp)).differentiableAt]
  change (∑ i : Fin 2, (-1 : ℤ)^i.val •
    fderiv ℝ (fun x => connectionForm x (i.removeNth v)) z (v i)) = _
  rw [Fin.sum_univ_two]
  simp only [(connectionForm_evaluated_hasFDerivAt z _).fderiv]
  simp only [_root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
  simp [Fin.removeNth, denominator_complex]
  ring

lemma extDeriv_connectionForm_basis (z : ℂ) :
    extDeriv connectionForm z ![1,Complex.I]=
      -2*Complex.I/(denominator z:ℂ)^2 := by
  rw [extDeriv_connectionForm]
  simp
  ring

/-- The normalized curvature is exactly the concrete positive area density. -/
lemma normalized_curvature_density (z : ℂ) :
    Complex.I/(2*Real.pi)*extDeriv connectionForm z ![1,Complex.I] =
      (fsDensity z:ℂ) := by
  rw [extDeriv_connectionForm_basis]
  simp only [fsDensity,denominator,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_pow,Complex.ofReal_add]
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hd : (1+(‖z‖:ℂ)^2)≠0 := by
    exact_mod_cast (denominator_pos z).ne'
  field_simp
  simp [Complex.I_sq]

lemma fsDensity_inverse_chart (z : ℂ) (hz : z≠0) :
    fsDensity z⁻¹*‖-(z^2)⁻¹‖^2=fsDensity z := by
  have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
  simp only [fsDensity,norm_inv,norm_neg,norm_pow]
  field_simp
  ring

lemma normalized_curvature_positive_direction (z v : ℂ) :
    (Complex.I/(2*Real.pi)*extDeriv connectionForm z ![v,Complex.I*v]).re=
      fsDensity z*‖v‖^2 := by
  have he : extDeriv connectionForm z ![v,Complex.I*v]=
      (‖v‖:ℂ)^2*extDeriv connectionForm z ![1,Complex.I] := by
    rw [extDeriv_connectionForm,extDeriv_connectionForm_basis]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,map_mul,Complex.conj_I]
    rw [←Complex.mul_conj']
    ring
  rw [he]
  have hh : Complex.I/(2*Real.pi)*((‖v‖:ℂ)^2*extDeriv connectionForm z ![1,Complex.I])=
      (fsDensity z:ℂ)*(‖v‖:ℂ)^2 := by
    rw [←normalized_curvature_density]
    ring
  rw [hh,←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]

lemma normalized_curvature_strictly_positive (z v : ℂ) (hv : v≠0) :
    0<(Complex.I/(2*Real.pi)*extDeriv connectionForm z ![v,Complex.I*v]).re := by
  rw [normalized_curvature_positive_direction]
  exact mul_pos (fsDensity_pos z) (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- Integral of the actual normalized exterior derivative in the finite chart. -/
lemma integral_normalized_curvature :
    (∫ z : ℂ, (Complex.I/(2*Real.pi)*
      extDeriv connectionForm z ![1,Complex.I]).re)=1 := by
  simp_rw [normalized_curvature_density,Complex.ofReal_re]
  exact integral_fsDensity

end WP.Geometry.FubiniStudy

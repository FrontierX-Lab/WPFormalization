import Papers.WP.Proof.Geometry.FubiniStudyMetric

noncomputable section
namespace WP.Geometry.FubiniStudy

open Complex ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff ComplexConjugate

lemma denominator_complex (z : ℂ) : (denominator z:ℂ)=1+z*conj z := by
  rw [Complex.mul_conj']
  simp [denominator]

lemma denominator_complex_ne_zero (z : ℂ) : (1:ℂ)+z*conj z≠0 := by
  rw [←denominator_complex]
  exact_mod_cast (denominator_pos z).ne'

/-- The (1,0) connection coefficient of the concrete dual tautological metric. -/
def connectionCoeff (z : ℂ) : ℂ := -conj z/(1+z*conj z)

lemma connectionCoeff_eq_weight (z : ℂ) :
    connectionCoeff z= -conj z*(frameWeight z:ℂ) := by
  rw [connectionCoeff,←denominator_complex,frameWeight,Complex.ofReal_inv,div_eq_mul_inv]

def connectionForm (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0:Fin 1)
    (connectionCoeff z • ContinuousLinearMap.id ℝ ℂ)

lemma connectionForm_apply (z : ℂ) (v : Fin 1 → ℂ) :
    connectionForm z v=connectionCoeff z*v 0 := rfl

lemma connectionCoeff_hasFDerivAt (z : ℂ) :
    HasFDerivAt connectionCoeff
      (((1+z*conj z)^2)⁻¹ •
        ((conj z)^2 • ContinuousLinearMap.id ℝ ℂ-(Complex.conjCLE:ℂ→L[ℝ]ℂ))) z := by
  have hd := ((hasFDerivAt_id z).mul Complex.conjCLE.hasFDerivAt).const_add 1
  have hi := (hasFDerivAt_inv' (𝕜:=ℝ) (denominator_complex_ne_zero z)).comp z hd
  have hh := Complex.conjCLE.hasFDerivAt.neg.mul hi
  convert hh using 1
  · funext w
    rfl
  · ext v
    simp only [_root_.smul_apply,_root_.sub_apply,
      ContinuousLinearMap.id_apply,_root_.add_apply,
      _root_.neg_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mulLeftRight_apply,Complex.conjCLE_apply,smul_eq_mul,
      Pi.neg_apply, Pi.mul_apply, Function.comp_apply, id_eq,
      ContinuousLinearEquiv.coe_coe]
    field_simp [denominator_complex_ne_zero z]
    ring

lemma connectionCoeff_contDiff : ContDiff ℝ ∞ connectionCoeff := by
  change ContDiff ℝ ∞ (fun z : ℂ => -conj z * (1+z*conj z)⁻¹)
  exact Complex.conjCLE.contDiff.neg.mul
    ((contDiff_const.add (contDiff_id.mul Complex.conjCLE.contDiff)).inv
      denominator_complex_ne_zero)

lemma connectionForm_contDiff : ContDiff ℝ ∞ connectionForm := by
  change ContDiff ℝ ∞ (fun z =>
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=ℂ) (F:=ℂ) (0:Fin 1))
      (connectionCoeff z • ContinuousLinearMap.id ℝ ℂ))
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=ℂ) (F:=ℂ) (0:Fin 1)).contDiff.comp
    (connectionCoeff_contDiff.smul contDiff_const)

/-- Metric compatibility, expressed using the actual real Fréchet derivative. -/
lemma connection_metric_compatible (z v : ℂ) :
    (fderiv ℝ frameWeight z v:ℂ) =
      (frameWeight z:ℂ)*(connectionCoeff z*v+conj (connectionCoeff z*v)) := by
  rw [(frameWeight_hasFDerivAt z).fderiv, connectionCoeff_eq_weight]
  simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply, Complex.inner,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow,
    two_smul, _root_.add_apply, Complex.ofReal_add, map_mul, map_neg, starRingEnd_self_apply, Complex.conj_ofReal]
  rw [Complex.re_eq_add_conj]
  simp only [map_mul,starRingEnd_self_apply]
  simp only [frameWeight,Complex.ofReal_inv]
  ring

/-- A complex (1,0) form in its tangent argument. -/
lemma connectionForm_complex_linear (z a v : ℂ) :
    connectionForm z (fun _ => a*v)=a*connectionForm z (fun _ => v) := by
  simp only [connectionForm_apply]
  ring

lemma connectionCoeff_inverse (z : ℂ) (hz : z≠0) :
    connectionCoeff z⁻¹= -z/(1+z*conj z) := by
  have hcz : conj z≠0 := by simpa using hz
  have hd : 1+z⁻¹*(conj z)⁻¹=(1+z*conj z)/(z*conj z) := by
    field_simp
    ring
  simp only [connectionCoeff,map_inv₀,hd]
  field_simp

/-- Gauge law for the genuine inverse-chart coordinate c/z. -/
lemma connection_inverse_chart (z c dc v : ℂ) (hz : z≠0) :
    (dc/z-c*v/z^2)+connectionCoeff z⁻¹*(-v/z^2)*(c/z)=
      (dc+connectionCoeff z*v*c)/z := by
  rw [connectionCoeff_inverse z hz,connectionCoeff]
  field_simp [hz,denominator_complex_ne_zero z]
  ring

end WP.Geometry.FubiniStudy

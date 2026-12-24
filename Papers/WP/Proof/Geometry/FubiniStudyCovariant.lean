import Papers.WP.Proof.Geometry.FubiniStudyConnection

noncomputable section
namespace WP.Geometry.FubiniStudy
open Complex ContinuousLinearMap
open scoped ContDiff ComplexConjugate

/-- The concrete covariant derivative in a holomorphic frame. -/
def localCovariantDerivative (s : ℂ → ℂ) (z v : ℂ) : ℂ :=
  fderiv ℝ s z v+connectionCoeff z*v*s z

lemma localCovariantDerivative_add (s t : ℂ → ℂ) (z v : ℂ)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    localCovariantDerivative (s+t) z v=
      localCovariantDerivative s z v+localCovariantDerivative t z v := by
  simp only [localCovariantDerivative,fderiv_add hs ht,add_apply,Pi.add_apply]
  ring

lemma localCovariantDerivative_leibniz (f s : ℂ → ℂ) (z v : ℂ)
    (hf : DifferentiableAt ℝ f z) (hs : DifferentiableAt ℝ s z) :
    localCovariantDerivative (f*s) z v=
      fderiv ℝ f z v*s z+f z*localCovariantDerivative s z v := by
  simp only [localCovariantDerivative,fderiv_mul hf hs,add_apply,smul_apply,
    smul_eq_mul,Pi.mul_apply]
  ring

/-- Metric compatibility for arbitrary differentiable sections, not only the frame. -/
lemma localCovariantDerivative_metric (s t : ℂ → ℂ) (z v : ℂ)
    (hs : DifferentiableAt ℝ s z) (ht : DifferentiableAt ℝ t z) :
    fderiv ℝ (fun w => framePairing w (s w) (t w)) z v =
      framePairing z (localCovariantDerivative s z v) (t z)+
        framePairing z (s z) (localCovariantDerivative t z v) := by
  have hh := ((Complex.conjCLE.hasFDerivAt.comp z hs.hasFDerivAt).mul ht.hasFDerivAt).mul
    (Complex.ofRealCLM.hasFDerivAt.comp z (frameWeight_hasFDerivAt z))
  have hh' : HasFDerivAt (fun w => framePairing w (s w) (t w))
      ((conj (s z)*t z) • (Complex.ofRealCLM ∘L
          (-((denominator z)^2)⁻¹ • (2 • innerSL ℝ z)))+
        (frameWeight z:ℂ) • (conj (s z) • fderiv ℝ t z+
          t z • ((Complex.conjCLE:ℂ →L[ℝ] ℂ) ∘L fderiv ℝ s z))) z := by
    convert hh using 1
    · funext w; rfl
    · rfl
  rw [hh'.fderiv]
  have hc := connection_metric_compatible z v
  rw [(frameWeight_hasFDerivAt z).fderiv] at hc
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,
    ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,Complex.ofRealCLM_apply] at hc ⊢
  rw [hc]
  simp only [framePairing,localCovariantDerivative,map_add,map_mul]
  ring

/-- The actual coordinate change of a section of the dual tautological line. -/
def inverseSection (s : ℂ → ℂ) (w : ℂ) : ℂ := w*s w⁻¹

lemma inverseSection_hasFDerivAt (s : ℂ → ℂ) (z : ℂ) (hz : z≠0)
    (hs : DifferentiableAt ℝ s z) :
    HasFDerivAt (inverseSection s)
      (z⁻¹ • ((fderiv ℝ s z) ∘L (-ContinuousLinearMap.mulLeftRight ℝ ℂ z z))+
        s z • ContinuousLinearMap.id ℝ ℂ) z⁻¹ := by
  have hs' : HasFDerivAt s (fderiv ℝ s z) (z⁻¹)⁻¹ := by simpa using hs.hasFDerivAt
  have h := (hasFDerivAt_id z⁻¹).mul
    (hs'.comp z⁻¹ (hasFDerivAt_inv' (𝕜:=ℝ) (inv_ne_zero hz)))
  convert h using 1
  · funext w; rfl
  · simp only [Function.comp_def,inv_inv,id_eq]

lemma inverseSection_derivative (s : ℂ → ℂ) (z v : ℂ) (hz : z≠0)
    (hs : DifferentiableAt ℝ s z) :
    fderiv ℝ (inverseSection s) z⁻¹ (-v/z^2)=
      fderiv ℝ s z v/z-s z*v/z^2 := by
  rw [(inverseSection_hasFDerivAt s z hz hs).fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,neg_apply,ContinuousLinearMap.mulLeftRight_apply,smul_eq_mul]
  have he : -(z*(-v/z^2)*z)=v := by field_simp
  rw [he]
  ring

/-- Covariant differentiation of genuine transformed sections satisfies the O(1)
gauge law, including the actual derivative of the inverse base coordinate. -/
lemma localCovariantDerivative_inverseSection (s : ℂ → ℂ) (z v : ℂ) (hz : z≠0)
    (hs : DifferentiableAt ℝ s z) :
    localCovariantDerivative (inverseSection s) z⁻¹ (-v/z^2)=
      localCovariantDerivative s z v/z := by
  rw [localCovariantDerivative,inverseSection_derivative s z v hz hs]
  simp only [inverseSection,inv_inv]
  convert connection_inverse_chart z (s z) (fderiv ℝ s z v) v hz using 1
  · simp only [div_eq_mul_inv]
    ring
  · rfl

end WP.Geometry.FubiniStudy

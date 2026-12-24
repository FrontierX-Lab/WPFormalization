import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ScaledBesselFunctions
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticObjects

/-! Exact critical values of the literal BC functions. No coefficient limit or
cell-series representation enters this dictionary. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis WP.V5.BC Set Filter
open scoped Topology

lemma critical_scaled_argument :
    (Real.pi:ℂ)^2*(criticalZ:ℂ)=(y₀:ℂ) := by
  rw [criticalZ]
  push_cast
  field_simp

lemma X_real_cast (y:ℝ) : X (y:ℂ)=(XR y:ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [X_im_ofReal,Complex.ofReal_im]

lemma markedEntire_critical (θ:ℝ) :
    markedEntire θ (criticalZ:ℂ)=(criticalF θ:ℂ) := by
  have hr : ((θ:ℂ)^2*(criticalZ:ℂ))=((θ^2*criticalZ:ℝ):ℂ) := by push_cast; rfl
  rw [markedEntire,hr]
  apply Complex.ext
  · simp only [criticalF,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
      Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  · simp only [Complex.mul_im,Complex.neg_im,Complex.ofReal_im,
      iteratedDeriv_X_im_ofReal,mul_zero,neg_zero,zero_mul,add_zero]

lemma markedEntire_critical_deriv (θ:ℝ) :
    deriv (markedEntire θ) (criticalZ:ℂ)=(criticalH θ:ℂ) := by
  rw [(markedEntire_hasDerivAt θ _).deriv]
  have hr : ((θ:ℂ)^2*(criticalZ:ℂ))=((θ^2*criticalZ:ℝ):ℂ) := by push_cast; rfl
  rw [hr,derivX_ofReal]
  rfl

lemma scaledInverseMap_critical :
    scaledInverseMap (criticalZ:ℂ)=(criticalXi:ℂ) := by
  rw [scaledInverseMap,critical_scaled_argument,X_real_cast]
  simp only [criticalXi,Complex.ofReal_div,Complex.ofReal_pow]
  rfl

lemma scaledInverseMap_critical_deriv :
    deriv scaledInverseMap (criticalZ:ℂ)=0 := by
  rw [(scaledInverseMap_hasDerivAt _).deriv,critical_scaled_argument,derivX_y₀_zero]

lemma scaledInverseMap_second_deriv (y:ℂ) :
    iteratedDeriv 2 scaledInverseMap y =
      (Real.pi:ℂ)^2*iteratedDeriv 2 X ((Real.pi:ℂ)^2*y) := by
  have he : deriv scaledInverseMap = fun z => deriv X ((Real.pi:ℂ)^2*z) :=
    funext (fun z => (scaledInverseMap_hasDerivAt z).deriv)
  have hd := ((iteratedDeriv_X_differentiable 1 _).hasDerivAt).comp y
    ((hasDerivAt_id y).const_mul ((Real.pi:ℂ)^2))
  simp only [iteratedDeriv_one,id_eq,mul_one] at hd
  have h2 (f:ℂ→ℂ) : iteratedDeriv 2 f=deriv (deriv f) := by
    rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  rw [h2 scaledInverseMap,h2 X,he]
  change deriv (deriv X ∘ fun z => (Real.pi:ℂ)^2*z) y=_
  rw [hd.deriv]
  ring

lemma scaledInverseMap_critical_second_neg :
    (iteratedDeriv 2 scaledInverseMap (criticalZ:ℂ)).re<0 := by
  rw [scaledInverseMap_second_deriv,critical_scaled_argument]
  have hre : ((Real.pi:ℂ)^2)=(Real.pi^2:ℝ) := by push_cast; rfl
  rw [hre]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos Real.pi_pos) iteratedDeriv_two_X_y₀_neg

lemma criticalH_eq_native (θ:ℝ) : criticalH θ=H θ := by
  simpa only [H,J0] using criticalH_eq_J0 θ

lemma criticalF_eq_native (θ:ℝ) : criticalF θ=Fcrit θ := by
  by_cases hθ : θ=0
  · subst θ
    rw [criticalF_zero,criticalZ_eq_firstJ0]
    simp only [Fcrit,↓reduceIte]
  · simp only [Fcrit,hθ,↓reduceIte]
    simpa only [J1] using criticalF_eq_J1 θ hθ

lemma criticalXi_eq_native : criticalXi=xiCrit := by
  simpa only [xiCrit,J1] using criticalXi_eq_J1

lemma criticalH_native_pos (θ:ℝ) (hθ:θ∈Ico 0 Real.pi) : 0<H θ := by
  rw [←criticalH_eq_native]
  exact criticalH_pos θ hθ

lemma criticalF_native_pos (θ:ℝ) (hθ:θ∈Icc 0 Real.pi) : 0<Fcrit θ := by
  rw [←criticalF_eq_native]
  exact criticalF_pos θ hθ

lemma criticalXi_native_pos : 0<xiCrit := by
  rw [←criticalXi_eq_native]
  exact criticalXi_pos

end WP.V5.Brownian.BC.CoefficientRoot

import Papers.WP.Proof.Coefficients.V5TriangularUniform.MomentJets

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

lemma lift_exponential_eventuallyEq (p : PMF ℕ) (ℓ : ℝ→ℂ)
    (he : ∀ θ∈Icc (-Real.pi) Real.pi,Complex.exp (ℓ θ)=lawCharacteristic p θ)
    (θ : ℝ) (hθ : θ∈Ioo (-Real.pi) Real.pi) :
    (fun t : ℝ => Complex.exp (ℓ t))=ᶠ[𝓝 θ] lawCharacteristic p := by
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
  exact he t ⟨ht.1.le,ht.2.le⟩

lemma lift_first_jet (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) (ℓ : ℝ→ℂ)
    (hd : DifferentiableAt ℝ ℓ 0) (hzero : ℓ 0=0)
    (he : ∀ θ∈Icc (-Real.pi) Real.pi,Complex.exp (ℓ θ)=lawCharacteristic p θ) :
    deriv ℓ 0=Complex.I*(lawMean p:ℂ) := by
  have heq := lift_exponential_eventuallyEq p ℓ he 0 (by constructor <;>linarith [Real.pi_pos])
  have hh := heq.deriv_eq
  rw [hd.hasDerivAt.cexp.deriv,characteristic_deriv_zero p hsecond,hzero,Complex.exp_zero,one_mul] at hh
  exact hh

lemma lift_derivative_eventuallyEq (p : PMF ℕ) (ℓ : ℝ→ℂ)
    (hd : ∀ θ∈Icc (-Real.pi) Real.pi,DifferentiableAt ℝ ℓ θ)
    (he : ∀ θ∈Icc (-Real.pi) Real.pi,Complex.exp (ℓ θ)=lawCharacteristic p θ) :
    deriv (lawCharacteristic p)=ᶠ[𝓝 (0:ℝ)] (fun t : ℝ => Complex.exp (ℓ t)*deriv ℓ t) := by
  filter_upwards [Ioo_mem_nhds (by linarith [Real.pi_pos] : -Real.pi<(0:ℝ)) Real.pi_pos] with t ht
  have hh := (lift_exponential_eventuallyEq p ℓ he t ht).deriv_eq
  rw [((hd t ⟨ht.1.le,ht.2.le⟩).hasDerivAt.cexp).deriv] at hh
  exact hh.symm

lemma lift_second_jet (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) (ℓ : ℝ→ℂ)
    (hd : ∀ θ∈Icc (-Real.pi) Real.pi,DifferentiableAt ℝ ℓ θ)
    (hd2 : DifferentiableAt ℝ (deriv ℓ) 0) (hzero : ℓ 0=0)
    (he : ∀ θ∈Icc (-Real.pi) Real.pi,Complex.exp (ℓ θ)=lawCharacteristic p θ) :
    iteratedDeriv 2 ℓ 0= -(lawVariance p:ℂ) := by
  have h0 : (0:ℝ)∈Icc (-Real.pi) Real.pi := by constructor <;>linarith [Real.pi_pos]
  have hfirst := lift_first_jet p hsecond ℓ (hd 0 h0) hzero he
  have hprod := (hd 0 h0).hasDerivAt.cexp.mul hd2.hasDerivAt
  change HasDerivAt (fun t : ℝ => Complex.exp (ℓ t)*deriv ℓ t)
    (Complex.exp (ℓ 0)*deriv ℓ 0*deriv ℓ 0+Complex.exp (ℓ 0)*deriv (deriv ℓ) 0) 0 at hprod
  have hh := (lift_derivative_eventuallyEq p ℓ hd he).deriv_eq
  rw [hprod.deriv] at hh
  simp only [hzero,Complex.exp_zero,one_mul] at hh
  have hdcf : deriv (lawCharacteristic p)=firstCharacteristicSeries p :=
    funext (fun θ => (characteristic_hasDerivAt p hsecond θ).deriv)
  rw [hdcf,(first_characteristic_hasDerivAt p hsecond 0).deriv,second_characteristic_zero p hsecond,hfirst] at hh
  have hvar := variance_second_moment_identity p hsecond
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [hvar]
  push_cast
  linear_combination -hh-(lawMean p:ℂ)^2*Complex.I_sq

end WP.V5.CoefficientsVolume.TriangularUniform

import Papers.WP.Proof.Coefficients.V5TriangularUniform.MomentDerivatives

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

def rawSecondMoment (p : PMF ℕ) : ℝ := ∑' j : ℕ,atomMass p j*(j:ℝ)^2

lemma first_characteristic_zero (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) :
    firstCharacteristicSeries p 0=Complex.I*(lawMean p:ℂ) := by
  have hh := ((first_moment_summable p hsecond).hasSum.mapL Complex.ofRealCLM).mul_left Complex.I
  change HasSum (fun j : ℕ => Complex.I*Complex.ofRealCLM (atomMass p j*(j:ℝ)))
    (Complex.I*(lawMean p:ℂ)) at hh
  have hs : HasSum (fun j : ℕ => (atomMass p j:ℂ)*(Complex.I*j)*Complex.exp (Complex.I*0*j))
      (Complex.I*(lawMean p:ℂ)) := by
    convert hh using 1
    funext j
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_natCast,mul_zero,zero_mul,Complex.exp_zero,mul_one]
    ring
  exact hs.tsum_eq

lemma second_characteristic_zero (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) :
    secondCharacteristicSeries p 0= -(rawSecondMoment p:ℂ) := by
  have hh := (hsecond.hasSum.mapL Complex.ofRealCLM).neg
  change HasSum (fun j : ℕ => -Complex.ofRealCLM (atomMass p j*(j:ℝ)^2))
    (-(rawSecondMoment p:ℂ)) at hh
  have hs : HasSum (fun j : ℕ => -(atomMass p j:ℂ)*(j:ℂ)^2*Complex.exp (Complex.I*0*j))
      (-(rawSecondMoment p:ℂ)) := by
    convert hh using 1
    funext j
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,mul_zero,zero_mul,Complex.exp_zero,mul_one]
    ring
  exact hs.tsum_eq

lemma variance_second_moment_identity (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) :
    lawVariance p=rawSecondMoment p-(lawMean p)^2 := by
  have hμ := (first_moment_summable p hsecond).hasSum
  change HasSum (fun j : ℕ => atomMass p j*(j:ℝ)) (lawMean p) at hμ
  have hs := (hsecond.hasSum.sub (hμ.mul_left (2*lawMean p))).add
    ((atom_hasSum_one p).mul_left ((lawMean p)^2))
  have hh : HasSum (fun j : ℕ => atomMass p j*((j:ℝ)-lawMean p)^2)
      (rawSecondMoment p-(lawMean p)^2) := by
    convert hs using 1
    · funext j
      ring
    · change rawSecondMoment p-(lawMean p)^2=rawSecondMoment p-2*lawMean p*lawMean p+(lawMean p)^2*1
      ring
  exact ((centered_second_summable p hsecond (lawMean p)).hasSum).unique hh

lemma characteristic_deriv_zero (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) :
    deriv (lawCharacteristic p) 0=Complex.I*(lawMean p:ℂ) := by
  rw [(characteristic_hasDerivAt p hsecond 0).deriv,first_characteristic_zero p hsecond]

lemma characteristic_second_deriv_zero (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) :
    iteratedDeriv 2 (lawCharacteristic p) 0= -(rawSecondMoment p:ℂ) := by
  have he : deriv (lawCharacteristic p)=firstCharacteristicSeries p :=
    funext (fun θ => (characteristic_hasDerivAt p hsecond θ).deriv)
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [he,(first_characteristic_hasDerivAt p hsecond 0).deriv,second_characteristic_zero p hsecond]

end WP.V5.CoefficientsVolume.TriangularUniform

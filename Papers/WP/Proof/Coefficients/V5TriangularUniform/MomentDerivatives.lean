import Papers.WP.Proof.Coefficients.V5TriangularUniform.Characteristic

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

def firstCharacteristicSeries (p : PMF ℕ) (θ : ℝ) : ℂ :=
  ∑' j : ℕ,(atomMass p j:ℂ)*(Complex.I*j)*Complex.exp (Complex.I*θ*j)

def secondCharacteristicSeries (p : PMF ℕ) (θ : ℝ) : ℂ :=
  ∑' j : ℕ,-(atomMass p j:ℂ)*(j:ℂ)^2*Complex.exp (Complex.I*θ*j)

lemma exponential_phase_derivative (j : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I*t*j))
      ((Complex.I*j)*Complex.exp (Complex.I*θ*j)) θ := by
  have hcast : HasDerivAt (fun t : ℝ => (t:ℂ)) (1:ℂ) θ := Complex.ofRealCLM.hasDerivAt
  have hphase : HasDerivAt (fun t : ℝ => Complex.I*t*j) (Complex.I*j) θ := by
    convert (hcast.const_mul Complex.I).mul_const (j:ℂ) using 1
    ring
  convert hphase.cexp using 1
  ring

lemma first_characteristic_term_norm (p : PMF ℕ) (j : ℕ) (θ : ℝ) :
    ‖(atomMass p j:ℂ)*(Complex.I*j)*Complex.exp (Complex.I*θ*j)‖=atomMass p j*j := by
  have he : Complex.I*(θ:ℂ)*(j:ℂ)=(((j:ℝ)*θ:ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (atom_nonneg p j),
    norm_mul,Complex.norm_I,Complex.norm_natCast,one_mul,he,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma second_characteristic_term_norm (p : PMF ℕ) (j : ℕ) (θ : ℝ) :
    ‖-(atomMass p j:ℂ)*(j:ℂ)^2*Complex.exp (Complex.I*θ*j)‖=atomMass p j*(j:ℝ)^2 := by
  have he : Complex.I*(θ:ℂ)*(j:ℂ)=(((j:ℝ)*θ:ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (atom_nonneg p j),
    norm_pow,Complex.norm_natCast,he,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma characteristic_hasDerivAt (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) (θ : ℝ) :
    HasDerivAt (lawCharacteristic p) (firstCharacteristicSeries p θ) θ := by
  have hterm (j : ℕ) (t : ℝ) :
      HasDerivAt (fun a : ℝ => (atomMass p j:ℂ)*Complex.exp (Complex.I*a*j))
        ((atomMass p j:ℂ)*(Complex.I*j)*Complex.exp (Complex.I*t*j)) t := by
    convert (exponential_phase_derivative j t).const_mul (atomMass p j:ℂ) using 1
    ring
  exact hasDerivAt_tsum (first_moment_summable p hsecond) hterm
    (fun j t => by rw [first_characteristic_term_norm]) (characteristic_hasSum p 0).summable θ

lemma first_characteristic_summable (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) (θ : ℝ) :
    Summable (fun j : ℕ => (atomMass p j:ℂ)*(Complex.I*j)*Complex.exp (Complex.I*θ*j)) := by
  apply Summable.of_norm_bounded (first_moment_summable p hsecond)
  intro j
  rw [first_characteristic_term_norm]

lemma first_characteristic_hasDerivAt (p : PMF ℕ)
    (hsecond : Summable (fun j : ℕ => atomMass p j*(j:ℝ)^2)) (θ : ℝ) :
    HasDerivAt (firstCharacteristicSeries p) (secondCharacteristicSeries p θ) θ := by
  have hterm (j : ℕ) (t : ℝ) :
      HasDerivAt (fun a : ℝ => (atomMass p j:ℂ)*(Complex.I*j)*Complex.exp (Complex.I*a*j))
        (-(atomMass p j:ℂ)*(j:ℂ)^2*Complex.exp (Complex.I*t*j)) t := by
    convert (exponential_phase_derivative j t).const_mul ((atomMass p j:ℂ)*(Complex.I*j)) using 1
    linear_combination (-(atomMass p j:ℂ)*(j:ℂ)^2*Complex.exp (Complex.I*t*j))*Complex.I_sq
  exact hasDerivAt_tsum hsecond hterm (fun j t => by rw [second_characteristic_term_norm])
    (first_characteristic_summable p hsecond 0) θ

end WP.V5.CoefficientsVolume.TriangularUniform

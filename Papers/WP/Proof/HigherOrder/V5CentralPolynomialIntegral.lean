import Papers.WP.Proof.HigherOrder.V5ActualCentralDeformationJets
import Papers.WP.Proof.HigherOrder.V5UncorrectedGaussianFirstIdentity
import Papers.WP.Proof.HigherOrder.V5CentralGaussianWeights
import Papers.WP.Proof.HigherOrder.V5CentralPointwiseTaylor
set_option maxHeartbeats 2800000
noncomputable section
namespace WP.HigherOrder.V5
open WP.Analysis Set Filter MeasureTheory
open scoped Topology

def centralTaylorDensity (L B:ℂ→ℂ) (t:ℝ) : ℂ :=
  (Real.exp (-(1/2:ℝ)*t^2):ℂ)*∑ n∈Finset.range 8,WP.coeff (fixedCentralDeformation L B t) n

lemma fixed_central_deformation_reflection (L B:ℂ→ℂ) (t:ℝ) :
    fixedCentralDeformation L B (-t)=(fun z:ℂ=>fixedCentralDeformation L B t (z*(-1))) := by
  funext z
  dsimp only [fixedCentralDeformation]
  simp only [Complex.ofReal_neg,neg_mul,neg_pow,Odd.neg_one_pow (by decide:Odd (3:ℕ))]
  congr 1
  ring_nf

lemma fixed_central_odd_integral (L B:ℂ→ℂ) (n:ℕ) (hn:Odd n) :
    (∫ t:ℝ,(Real.exp (-(1/2:ℝ)*t^2):ℂ)*WP.coeff (fixedCentralDeformation L B t) n)=0 := by
  let f:ℝ→ℂ := fun t=>(Real.exp (-(1/2:ℝ)*t^2):ℂ)*WP.coeff (fixedCentralDeformation L B t) n
  have ho (t:ℝ):f (-t)=-f t := by
    dsimp only [f]
    rw [neg_sq,fixed_central_deformation_reflection,coeff_complex_scale_right,hn.neg_one_pow]
    ring
  have he := integral_neg_eq_self f volume
  simp_rw [ho] at he
  rw [integral_neg] at he
  change (∫ t:ℝ,f t)=0
  linear_combination -(1/2:ℂ)*he

lemma central_coefficient_density_integrable (p n:ℕ) (x:ℝ) (a:ℂ) (L B:ℂ→ℂ)
    (hcoeff:∀ t:ℝ, WP.coeff (fixedCentralDeformation L B t) n=
      a^n*Polynomial.eval₂ Complex.ofRealHom ((t:ℂ)*Complex.I) (extractionExpPolynomial p x n)) :
    Integrable (fun t:ℝ=>(Real.exp (-(1/2:ℝ)*t^2):ℂ)*WP.coeff (fixedCentralDeformation L B t) n) := by
  have hi := (imaginary_gaussian_polynomial_integrable (extractionExpPolynomial p x n)).const_mul (a^n)
  convert hi using 1
  ext t
  rw [hcoeff]
  simp only [Polynomial.eval_map,Complex.real_smul]
  rw [mul_comm (t:ℂ) Complex.I]
  ring

lemma central_coefficient_density_integral (p n:ℕ) (x:ℝ) (a:ℂ) (L B:ℂ→ℂ)
    (hcoeff:∀ t:ℝ, WP.coeff (fixedCentralDeformation L B t) n=
      a^n*Polynomial.eval₂ Complex.ofRealHom ((t:ℂ)*Complex.I) (extractionExpPolynomial p x n)) :
    (∫ t:ℝ,(Real.exp (-(1/2:ℝ)*t^2):ℂ)*WP.coeff (fixedCentralDeformation L B t) n)=
      a^n*(Real.sqrt (2*Real.pi):ℂ)*(gaussianFunctional (extractionExpPolynomial p x n):ℂ) := by
  have he:(fun t:ℝ=>(Real.exp (-(1/2:ℝ)*t^2):ℂ)*WP.coeff (fixedCentralDeformation L B t) n)=
      (fun t:ℝ=>a^n*(Real.exp (-(1/2:ℝ)*t^2) •
        ((extractionExpPolynomial p x n).map Complex.ofRealHom).eval (Complex.I*(t:ℂ)))) := by
    funext t
    rw [hcoeff]
    simp only [Polynomial.eval_map,Complex.real_smul]
    rw [mul_comm (t:ℂ) Complex.I]
    ring
  rw [he,integral_const_mul,gaussianFunctional_integral_realization]
  ring

lemma central_taylor_density_integral (p:ℕ) (x h:ℝ) (hh:0 < h) (L B:ℂ→ℂ)
    (hcoeff:∀ t:ℝ, ∀ n:ℕ, WP.coeff (fixedCentralDeformation L B t) n=
      ((Real.sqrt h:ℂ)⁻¹)^n*Polynomial.eval₂ Complex.ofRealHom ((t:ℂ)*Complex.I) (extractionExpPolynomial p x n)) :
    Integrable (centralTaylorDensity L B) ∧
      (∫ t:ℝ,centralTaylorDensity L B t)=(Real.sqrt (2*Real.pi):ℂ)*
        ∑ j∈Finset.range 4,((WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x:ℝ):ℂ)/(h:ℂ)^j := by
  have hi (n:ℕ) := central_coefficient_density_integrable p n x (Real.sqrt h:ℂ)⁻¹ L B (fun t=>hcoeff t n)
  have he:centralTaylorDensity L B=(fun t:ℝ=>∑ n∈Finset.range 8,
      (Real.exp (-(1/2:ℝ)*t^2):ℂ)*WP.coeff (fixedCentralDeformation L B t) n) := by
    funext t
    exact Finset.mul_sum _ _ _
  have hsumint:Integrable (centralTaylorDensity L B) := by
    rw [he]
    exact integrable_finsetSum _ (fun n _=>hi n)
  refine ⟨hsumint,?_⟩
  rw [he,integral_finsetSum _ (fun n _=>hi n)]
  change (∑ n∈Finset.range (2*4),_) = _
  rw [gaussian_sum_range_pairs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [fixed_central_odd_integral L B (2*j+1) (by exact ⟨j,rfl⟩),add_zero,
    central_coefficient_density_integral p (2*j) x (Real.sqrt h:ℂ)⁻¹ L B (fun t=>hcoeff t (2*j))]
  have hs:(Real.sqrt h:ℂ)^2=(h:ℂ) := by exact_mod_cast Real.sq_sqrt hh.le
  rw [show 2*j=2*j from rfl,pow_mul,inv_pow,hs]
  dsimp only [WP.V5.Task2.HigherOrder.gaussianModelCoefficient]
  ring
end WP.HigherOrder.V5

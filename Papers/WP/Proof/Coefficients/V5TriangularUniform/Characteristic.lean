import Papers.WP.Proof.Statements.V5.CoefficientsWindows.TriangularDefinitions
import Papers.WP.Proof.Coefficients.V5TriangularPMFBounds.TwoAtom
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Probability.ProbabilityMassFunction.Integrals

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.TriangularUniform
open Set Filter MeasureTheory WP.Task2.CoefficientsWindows WP.V5.CoefficientsVolume.TriangularPMF
open scoped Topology

lemma characteristic_term_norm (p : PMF ℕ) (j : ℕ) (θ : ℝ) :
    ‖(atomMass p j:ℂ)*Complex.exp (Complex.I*θ*j)‖=atomMass p j := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (atom_nonneg p j)]
  have he : Complex.I*(θ:ℂ)*(j:ℂ)=(((j:ℝ)*θ:ℝ):ℂ)*Complex.I := by push_cast;ring
  rw [he,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma characteristic_hasSum (p : PMF ℕ) (θ : ℝ) :
    HasSum (fun j : ℕ => (atomMass p j:ℂ)*Complex.exp (Complex.I*θ*j)) (lawCharacteristic p θ) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (atom_hasSum_one p).summable
  intro j
  rw [characteristic_term_norm]

lemma characteristic_continuous (p : PMF ℕ) : Continuous (lawCharacteristic p) := by
  apply continuous_tsum
    (fun j => by fun_prop : ∀ j : ℕ,Continuous (fun θ : ℝ => (atomMass p j:ℂ)*Complex.exp (Complex.I*θ*j)))
    (atom_hasSum_one p).summable
  intro j θ
  rw [characteristic_term_norm]

lemma characteristic_zero (p : PMF ℕ) : lawCharacteristic p 0=1 := by
  have hh := (atom_hasSum_one p).mapL Complex.ofRealCLM
  have he := characteristic_hasSum p 0
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one] at he
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one] at hh
  exact he.unique hh

lemma characteristic_norm_le_one (p : PMF ℕ) (θ : ℝ) : ‖lawCharacteristic p θ‖≤1 := by
  apply (characteristic_hasSum p θ).norm_le_of_bounded (atom_hasSum_one p)
  intro j
  rw [characteristic_term_norm]

end WP.V5.CoefficientsVolume.TriangularUniform

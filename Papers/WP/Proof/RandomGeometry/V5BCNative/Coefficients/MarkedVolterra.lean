import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MarkedConvolutionAlgebra
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual entire Bessel Volterra convolution, proved by the factorial
series, beta integrals and Catalan convolution with absolute domination. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set Filter MeasureTheory Finset

def convolutionMajorant (n:ℕ) (y:ℂ) (T:ℝ) : ℝ :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,markedMajorant y T ij.1*markedMajorant y T ij.2

lemma convolutionMajorant_summable (y:ℂ) (T:ℝ) :
    Summable (fun n:ℕ=>convolutionMajorant n y T) := by
  unfold convolutionMajorant
  exact summable_sum_mul_antidiagonal_of_summable_mul
    ((markedMajorant_summable y T).mul_of_nonneg (markedMajorant_summable y T)
      (markedMajorant_nonneg y T) (markedMajorant_nonneg y T))

lemma convolutionBlock_hasSum (y:ℂ) (θ t:ℝ) :
    HasSum (fun n:ℕ=>convolutionBlock n y θ t)
      (markedEntire t y*markedEntire (θ-t) y) := by
  have h1:=markedTerm_norm_summable y t
  have h2:=markedTerm_norm_summable y (θ-t)
  have hs:=summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2
  change Summable (fun n:ℕ=>‖convolutionBlock n y θ t‖) at hs
  have he:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2
  rw [(marked_hasSum y t).tsum_eq,(marked_hasSum y (θ-t)).tsum_eq] at he
  change markedEntire t y*markedEntire (θ-t) y=∑' n:ℕ,convolutionBlock n y θ t at he
  rw [he]
  exact hs.of_norm.hasSum

lemma convolutionBlock_norm_bound (n:ℕ) (y:ℂ) (θ t:ℝ) (ht:t ∈ Icc 0 θ) :
    ‖convolutionBlock n y θ t‖ ≤ convolutionMajorant n y θ := by
  have htA:|t| ≤ θ := by rw [abs_of_nonneg ht.1];exact ht.2
  have htB:|θ-t| ≤ θ := by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)];linarith [ht.1]
  unfold convolutionBlock convolutionMajorant
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro ij _
  rw [norm_mul]
  exact mul_le_mul (markedTerm_majorant y θ t htA ij.1)
    (markedTerm_majorant y θ (θ-t) htB ij.2) (norm_nonneg _) (markedMajorant_nonneg y θ ij.1)

lemma convolution_integrals_hasSum (y:ℂ) (θ:ℝ) (hθ:0 ≤ θ) :
    HasSum (fun n:ℕ=>∫ t:ℝ in 0..θ,convolutionBlock n y θ t)
      (∫ t:ℝ in 0..θ,markedEntire t y*markedEntire (θ-t) y) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n:ℕ=>(fun _:ℝ=>convolutionMajorant n y θ))
    (fun n=>(convolutionBlock_continuous n y θ).aestronglyMeasurable)
  · intro n
    filter_upwards with t ht
    rw [uIoc_of_le hθ] at ht
    exact convolutionBlock_norm_bound n y θ t ⟨ht.1.le,ht.2⟩
  · filter_upwards with t _
    exact convolutionMajorant_summable y θ
  · exact intervalIntegrable_const
  · filter_upwards with t _
    exact convolutionBlock_hasSum y θ t

lemma actual_marked_volterra_convolution (y:ℂ) (θ:ℝ) (hθ:0 ≤ θ) :
    (∫ t:ℝ in 0..θ,markedEntire t y*markedEntire (θ-t) y)=
      2*(θ:ℂ)*y^2*iteratedDeriv 3 WP.X ((θ:ℂ)^2*y) := by
  have hA:=convolution_integrals_hasSum y θ hθ
  have hterms : (fun n:ℕ=>∫ t:ℝ in 0..θ,convolutionBlock n y θ t)=
      fun n:ℕ=>(2*(θ:ℂ)*y^2)*((-1:ℂ)^n*((θ:ℂ)^2*y)^n/
        ((n.factorial:ℂ)*((n+2).factorial:ℂ))) :=
    funext (fun n=>convolutionBlock_integral_coefficient n y θ hθ)
  rw [hterms] at hA
  exact hA.unique ((thirdDerivative_hasSum ((θ:ℂ)^2*y)).mul_left (2*(θ:ℂ)*y^2))

end WP.V5.Brownian.BC.CoefficientRoot

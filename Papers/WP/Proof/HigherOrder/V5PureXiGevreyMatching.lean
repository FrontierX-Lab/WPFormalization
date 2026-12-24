import Papers.WP.Proof.HigherOrder.V5AffineStirlingGevrey
import Papers.WP.Proof.HigherOrder.V5PureXiGevreySeries
import Papers.WP.Proof.HigherOrder.V5PureXiLogarithm
import Papers.WP.Proof.Analysis.GevreyOneSequence
import Papers.WP.Proof.Analysis.GevreyOneExp

noncomputable section
namespace WP.HigherOrder.V5
open Filter PowerSeries

/-- A real formula for the logarithm in the exact IZ conversion. -/
def actualPureXiLogModel (h : ℝ) : ℝ :=
  affineStirlingValue (-2) (3*h)+affineStirlingValue (-1/2) (2*h)+
    -affineStirlingValue (-5) (5*h)+
    -Real.log (1+(-1:ℝ)/h)+ -Real.log (1+(-(3/5):ℝ)/h)

lemma actualPureXiLogModel_gevrey :
    Analysis.GevreyOneAsymptotic actualPureXiLogModel actualPureXiLogSeries := by
  have h3 := Analysis.GevreyOneAsymptotic.rescale_argument _ _
    (affine_stirling_neg_nat_gevrey 2) 3 (by norm_num)
  have h2 := Analysis.GevreyOneAsymptotic.rescale_argument _ _
    affine_stirling_neg_half_gevrey 2 (by norm_num)
  have h5 := Analysis.GevreyOneAsymptotic.neg _ _
    (Analysis.GevreyOneAsymptotic.rescale_argument _ _
      (affine_stirling_neg_nat_gevrey 5) 5 (by norm_num))
  have h1 := Analysis.GevreyOneAsymptotic.neg _ _ (linear_log_gevrey (-1))
  have h35 := Analysis.GevreyOneAsymptotic.neg _ _ (linear_log_gevrey (-(3/5)))
  have he := Analysis.GevreyOneAsymptotic.add _ _ _ _
    (Analysis.GevreyOneAsymptotic.add _ _ _ _
      (Analysis.GevreyOneAsymptotic.add _ _ _ _
        (Analysis.GevreyOneAsymptotic.add _ _ _ _ h3 h2) h5) h1) h35
  rw [actualPureXiLogSeries_identity]
  convert he using 1
  funext h
  norm_num [actualPureXiLogModel]

lemma actualPureXiLogModel_nat (g : ℕ) (hg : 2 ≤ g) :
    actualPureXiLogModel g = Real.log (actualPureXi g) := by
  rw [actualPureXi_log_identity g hg]
  dsimp [actualPureXiLogModel,affineStirlingValue]
  push_cast
  rw [show (1+(-1:ℝ)/(g:ℝ)) = 1-1/(g:ℝ) by ring,
    show (1+(-(3/5):ℝ)/(g:ℝ)) = 1-3/(5*(g:ℝ)) by ring]
  ring

lemma actualPureXi_gevrey_sequence :
    Analysis.GevreyOneSequence (fun g : ℕ => (g:ℝ)) actualPureXi
      (finiteExp actualPureXiLogSeries) := by
  have he := Analysis.GevreyOneAsymptotic.exp_zero _ _ actualPureXiLogModel_gevrey
    actualPureXiLogSeries_constant
  have hs := Analysis.GevreyOneSequence.of_real (fun g : ℕ => (g:ℝ))
    tendsto_natCast_atTop_atTop _ _ he
  apply Analysis.GevreyOneSequence.congr _ _ _ _ hs
  filter_upwards [eventually_ge_atTop 2] with g hg
  rw [actualPureXiLogModel_nat g hg,Real.exp_log (actualPureXi_pos g hg)]

end WP.HigherOrder.V5

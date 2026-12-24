import Papers.WP.Proof.Intersection.KdV.GenusKdV.DimensionRecursion
import Papers.WP.Proof.Intersection.KdV.GenusKdV.ZeroPivot
import Papers.WP.Proof.Intersection.KdV.GenusKdV.OffDimension

noncomputable section
namespace WP.Analysis.DifferentialPolynomials

/-- The actual genus coefficients satisfy precisely the original weighted DVV
interface for every natural pivot, with its original complexity threshold. -/
theorem tauPsi_dvv (g p : ℕ) (L : List ℤ) (hL : ∀ k ∈ L, 0≤k)
    (hc : 2≤WP.complexity g (L.length+1)) :
    WP.weighted tauPsi g ((p:ℤ)::L)=WP.dvvRHS tauPsi g p L := by
  by_cases hd : ((p:ℤ)::L).sum=3*(g:ℤ)-3+((p:ℤ)::L).length
  · cases p with
    | zero => exact tauPsi_dvv_zero_of_dimension g L hL hc hd
    | succ n => exact tauPsi_dvv_positive_of_dimension g n L hL hc hd
  · rw [weighted_tauPsi_of_wrong_dimension g _ hd, tauPsi_dvvRHS_of_wrong_dimension g p L hd]

end WP.Analysis.DifferentialPolynomials

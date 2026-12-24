import Papers.WP.Proof.HigherOrder.V5AffineStirlingSeries

noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

/-- Literal source Bernoulli formula; definitionally the public endpoint series. -/
def actualPureXiLogSeries : Series := PowerSeries.mk (fun n =>
  if n = 0 then 0 else
    (-1 : ℝ)^(n+1) / ((n : ℝ)*(n+1)) *
      ((bernoulliPolynomialValue (n+1) (-2) : ℝ)/(3:ℝ)^n +
       (bernoulliPolynomialValue (n+1) (-1/2) : ℝ)/(2:ℝ)^n -
       (bernoulliPolynomialValue (n+1) (-5) : ℝ)/(5:ℝ)^n) +
    (1+(3/5 : ℝ)^n)/(n : ℝ))

lemma linearLogSeries_negative_coeff (b : ℝ) (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (linearLogSeries (-b)) = -b^n/(n:ℝ) := by
  rw [linearLogSeries_coeff, ite_eq_right hn, neg_pow]
  have hs : (-1:ℝ)^(n+1)*(-1:ℝ)^n = -1 := by
    rw [←pow_add, show n+1+n=2*n+1 by omega]
    exact (show Odd (2*n+1) from ⟨n,by omega⟩).neg_one_pow
  calc
    _ = ((-1:ℝ)^(n+1)*(-1:ℝ)^n)*b^n/(n:ℝ) := by ring
    _ = _ := by rw [hs]; ring

lemma actualPureXiLogSeries_identity :
    actualPureXiLogSeries =
      PowerSeries.rescale (3:ℝ)⁻¹ (affineStirlingSeries (-2))+
      PowerSeries.rescale (2:ℝ)⁻¹ (affineStirlingSeries (-1/2))+
      -(PowerSeries.rescale (5:ℝ)⁻¹ (affineStirlingSeries (-5)))+
      -linearLogSeries (-1)+ -linearLogSeries (-(3/5)) := by
  ext n
  by_cases hn : n = 0
  · subst n
    simp only [actualPureXiLogSeries,PowerSeries.coeff_mk,map_add,map_neg,
      PowerSeries.coeff_rescale,affineStirlingSeries_coeff,linearLogSeries_coeff]
    norm_num
  · simp only [actualPureXiLogSeries,PowerSeries.coeff_mk,ite_eq_right hn,map_add,map_neg,
      PowerSeries.coeff_rescale,affineStirlingSeries_coeff]
    rw [show (-1:ℝ) = -(1:ℝ) by ring, linearLogSeries_negative_coeff 1 n hn,
      linearLogSeries_negative_coeff (3/5) n hn]
    simp only [one_pow, inv_pow]
    ring

@[simp] lemma actualPureXiLogSeries_constant : constantCoeff actualPureXiLogSeries = 0 := by
  simp [actualPureXiLogSeries]

end WP.HigherOrder.V5

import Papers.WP.Proof.HigherOrder.V5PurePsiEndpointGevrey
import Papers.WP.Proof.HigherOrder.PureEndpointFirstOrder
import Papers.WP.Proof.HigherOrder.ShiftExtraction

noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma purePsiEndpoint_first_coefficients :
    PowerSeries.coeff 0 actualPurePsiEndpointSeries = 1 ∧
    PowerSeries.coeff 1 actualPurePsiEndpointSeries = -2/9 := by
  have hz1 : PowerSeries.coeff 1 endpointZ = -1/8 := by
    norm_num [endpointZ,Finset.sum_range_succ,PowerSeries.coeff_one_mul]
  have hshift (c : ℝ) (f : Series) : PowerSeries.coeff 1 (complexityShift c f) = PowerSeries.coeff 1 f := by
    rw [complexityShift_coeff_sum_positive c f 1 (by norm_num)]
    norm_num [Finset.sum_range_succ]
  have hxi1 : PowerSeries.coeff 1 actualPureXiLogSeries = -23/144 := by
    norm_num [actualPureXiLogSeries,bernoulliPolynomialValue,Finset.sum_range_succ]
  have hzero : PowerSeries.coeff 0 actualZeroInstantonGSeries = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff,actualZeroInstantonGSeries,complexityShift_constant,←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_rescale]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have hone : PowerSeries.coeff 1 actualZeroInstantonGSeries = -1/16 := by
    rw [actualZeroInstantonGSeries,hshift,PowerSeries.coeff_rescale,hz1]
    norm_num
  have hz0 : constantCoeff actualZeroInstantonGSeries = 1 := by simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hzero
  constructor
  · rw [actualPurePsiEndpointSeries,PowerSeries.coeff_zero_eq_constantCoeff,map_mul,finiteExp_constant,mul_one,←PowerSeries.coeff_zero_eq_constantCoeff,hzero]
  · simp only [actualPurePsiEndpointSeries,PowerSeries.coeff_one_mul]
    norm_num [finiteExp,Finset.sum_range_succ,hz0,hone,hxi1]

lemma pureC_twos_first_correction (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      |Real.pi*pureC P g (List.replicate (3*g-3) 2)-(1-2/(9*(g:ℝ)))| ≤ C/(g:ℝ)^2 := by
  obtain ⟨C,B,hC,hB,herr⟩ := purePsiEndpoint_all_orders P
  refine ⟨2*C*B^2,by positivity,2,le_rfl,?_⟩
  intro g hg
  have he := herr g 1 hg
  obtain ⟨hzero,hone⟩ := purePsiEndpoint_first_coefficients
  simp only [Analysis.inversePowerTruncation,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add,hzero,hone,pow_zero,div_one,pow_one,Nat.reduceAdd,Nat.factorial_two,Nat.cast_ofNat] at he
  convert he using 1 <;> congr 1 <;> ring

end WP.HigherOrder.V5

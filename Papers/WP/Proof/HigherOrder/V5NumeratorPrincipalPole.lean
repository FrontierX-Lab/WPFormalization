import Papers.WP.Proof.HigherOrder.V5CorrectedNumeratorCoefficient
import Papers.WP.Proof.HigherOrder.V5NumeratorMixedOrigin
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries Set Filter Asymptotics
open scoped Topology

lemma origin_inverse_weight_even (r:ℕ) :
    originInverseWeight (2*r)=ᶠ[𝓝[>] (0:ℝ)] (fun x:ℝ=>((Psi x)^r)⁻¹) := by
  filter_upwards [origin_small_positive_mean] with x hx
  simp only [originInverseWeight,pow_mul,Real.sq_sqrt hx.2.1.le]

lemma origin_inverse_psi_power_bound (r N:ℕ) (hr:2*r  ≤  N) :
    (fun x:ℝ=>((Psi x)^r)⁻¹)=O[𝓝[>] (0:ℝ)] originInverseWeight N := by
  exact ((isBigO_refl (originInverseWeight (2*r)) _).congr'
    (origin_inverse_weight_even r) EventuallyEq.rfl).trans (origin_inverse_weight_mono _ _ hr)

lemma corrected_even_origin_bounded (P:PsiTheory) (p:ℕ) (hp:1  ≤  p) (i:ℕ) :
    (fun x:ℝ=>PowerSeries.coeff i (correctedEvenSeries P p x))
      =O[𝓝[>] (0:ℝ)] (fun _=>(1:ℝ)) := by
  obtain ⟨D,-,hbound⟩ := actual_corrected_even_coefficient_bound P p hp i
  apply IsBigO.of_bound D
  filter_upwards [origin_small_positive_mean] with x hx
  simpa only [Real.norm_eq_abs,norm_one,mul_one] using hbound x hx.1

lemma numerator_principal_split (P:PsiTheory) (p j:ℕ) (x:ℝ) :
    PowerSeries.coeff (2*j) (extractionNumerator P p x)-PowerSeries.coeff j poissonStirlingSeries/(Psi x)^j=
      ∑ i∈Finset.range j,PowerSeries.coeff (i+1) (correctedEvenSeries P p x)*
        PowerSeries.coeff (j-(i+1)) poissonStirlingSeries/(Psi x)^(j-(i+1)) := by
  rw [even_numerator_corrected_convolution,Finset.sum_range_succ']
  simp only [Nat.sub_zero,coeff_zero_eq_constantCoeff,corrected_even_constant,one_mul]
  ring

lemma numerator_principal_origin_bound (P:PsiTheory) (p:ℕ) (hp:1  ≤  p) (j:ℕ) (hj:1  ≤  j) :
    (fun x:ℝ=>PowerSeries.coeff (2*j) (extractionNumerator P p x)-PowerSeries.coeff j poissonStirlingSeries/(Psi x)^j)
      =O[𝓝[>] (0:ℝ)] originInverseWeight (2*j-2) := by
  have he : (fun x:ℝ=>PowerSeries.coeff (2*j) (extractionNumerator P p x)-PowerSeries.coeff j poissonStirlingSeries/(Psi x)^j)=
      ∑ i∈Finset.range j,(fun x:ℝ=>PowerSeries.coeff (i+1) (correctedEvenSeries P p x)*
        PowerSeries.coeff (j-(i+1)) poissonStirlingSeries/(Psi x)^(j-(i+1))) := by
    funext x
    simpa only [Finset.sum_apply] using numerator_principal_split P p j x
  rw [he]
  apply IsBigO.sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hraw := (corrected_even_origin_bounded P p hp (i+1)).const_mul_left
    (PowerSeries.coeff (j-(i+1)) poissonStirlingSeries)
  have hden := origin_inverse_psi_power_bound (j-(i+1)) (2*j-2) (by omega)
  have hb := hraw.mul hden
  apply hb.congr
  · intro x
    rw [div_eq_mul_inv]
    ring
  · intro x
    exact one_mul _
end WP.HigherOrder.V5

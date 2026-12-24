import Papers.WP.Proof.HigherOrder.V5ActualUnshiftedPathSeries
import Papers.WP.Proof.HigherOrder.V5FiniteLinearExtraction

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining2

lemma actual_merger_coefficient_allocations (P : PsiTheory) (σ : ℝ) (hσ : 0 < σ)
    (hσρ : σ < Real.log kernelReferenceRadius) (z : ℂ) (hz : z ∈ kernelReferenceDomain)
    (d : List ℕ) (pivot j : ℕ) (hj : 1 ≤ j) :
    PowerSeries.coeff j (ComplexCanonical.mergerSeries kernelReferenceRoot z (completeComplexJet P z)
      d[pivot]! (d.eraseIdx pivot)) =
      ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, ∑ q ∈ Finset.range j,
        if i+k+q=j-1 then allocatedLinearTerm P z d pivot k q (.merger i) else 0 := by
  let tail := d.eraseIdx pivot
  let t := d[pivot]!
  let G := ∑ other ∈ Finset.range tail.length, PowerSeries.C (2*(tail[other]!:ℂ)+1)*
    unshiftedMergerChildSeries P z tail t other
  have hG : ComplexCanonical.complexityShift 1 G =
      ∑ other ∈ Finset.range tail.length, PowerSeries.C (2*(tail[other]!:ℂ)+1)*
        ComplexCanonical.coefficientSum (fun l => if 1 ≤ t+tail[other]!+l then
          PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*
            ComplexCanonical.complexityShift 1 (ComplexCanonical.formalProfile P kernelReferenceRoot z
              ((t+tail[other]!+l-1)::tail.eraseIdx other)) else 0) := by
    rw [complex_shift_finset_sum]
    apply Finset.sum_congr rfl
    intro other hother
    rw [complex_shift_mul_constant,shifted_actual_merger_child_series P σ hσ hσρ z hz tail t other
      (Finset.mem_range.mp hother)]
  have he : ComplexCanonical.mergerSeries kernelReferenceRoot z (completeComplexJet P z) t tail =
      PowerSeries.C (ComplexCanonical.kernelA kernelReferenceRoot z)*ComplexCanonical.shiftVariable 1*
        ComplexCanonical.complexityShift 1 (ComplexCanonical.formalCusp P kernelReferenceRoot z tail.length)*
        ComplexCanonical.complexityShift 1 G := by
    rw [hG]
    rfl
  change PowerSeries.coeff j (ComplexCanonical.mergerSeries kernelReferenceRoot z (completeComplexJet P z) t tail) = _
  rw [he,linear_merger_coefficient_extraction _ _ _ j hj]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs
  · simp only [G,map_sum,PowerSeries.coeff_C_mul,unshiftedMergerChildSeries_coeff,
      ComplexCanonical.formalCusp,PowerSeries.coeff_mk]
    change ComplexCanonical.kernelA kernelReferenceRoot z*
      ComplexCanonical.cuspCoefficient P kernelReferenceRoot z tail.length i*
      (∑ other ∈ Finset.range tail.length, (2*(tail[other]!:ℂ)+1)*mergerChildSum P z tail t k other)*
      PowerSeries.coeff q (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i+k)) = _
    unfold allocatedLinearTerm linearShiftCoefficient shiftedScalarOrder
    dsimp only
    change _ = ComplexCanonical.kernelA kernelReferenceRoot z*
      ComplexCanonical.cuspCoefficient P kernelReferenceRoot z tail.length i*
      PowerSeries.coeff q (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+i+k))*
      (∑ other ∈ Finset.range tail.length, (2*(tail[other]!:ℂ)+1)*mergerChildSum P z tail t k other)
    ring
  · rfl

lemma actual_nonseparating_coefficient_allocations (P : PsiTheory) (σ : ℝ) (hσ : 0 < σ)
    (hσρ : σ < Real.log kernelReferenceRadius) (z : ℂ) (hz : z ∈ kernelReferenceDomain)
    (d : List ℕ) (pivot j : ℕ) (hj : 1 ≤ j) :
    PowerSeries.coeff j (ComplexCanonical.nonseparatingSeries kernelReferenceRoot z (completeComplexJet P z)
      d[pivot]! (d.eraseIdx pivot)) =
      ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, ∑ q ∈ Finset.range j,
        if i+k+q=j-1 then ∑ i1 ∈ Finset.range (i+1),
          allocatedLinearTerm P z d pivot k q (.nonseparating i1 (i-i1)) else 0 := by
  let tail := d.eraseIdx pivot
  let t := d[pivot]!
  change PowerSeries.coeff j (ComplexCanonical.nonseparatingSeries kernelReferenceRoot z (completeComplexJet P z) t tail) = _
  have he : ComplexCanonical.nonseparatingSeries kernelReferenceRoot z (completeComplexJet P z) t tail =
      PowerSeries.C (2*ComplexCanonical.kernelA kernelReferenceRoot z)*ComplexCanonical.shiftVariable 1*
        ComplexCanonical.complexityShift 1 (ComplexCanonical.formalCusp P kernelReferenceRoot z (tail.length+2))*
        ComplexCanonical.formalGenus P kernelReferenceRoot z (tail.length+1)*
        ComplexCanonical.complexityShift 1 (unshiftedNonseparatingChildSeries P z tail t) := by
    rw [←shifted_actual_nonseparating_child_series P σ hσ hσρ z hz tail t]
    rfl
  rw [he,linear_shifted_coefficient_extraction _ _ _ _ j hj]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs
  · apply Finset.sum_congr rfl
    intro i1 hi1
    simp only [ComplexCanonical.formalCusp,ComplexCanonical.formalGenus,PowerSeries.coeff_mk,
      unshiftedNonseparatingChildSeries_coeff]
    unfold allocatedLinearTerm linearShiftCoefficient shiftedScalarOrder
    dsimp only
    ring
  · rfl

lemma actual_full_linear_coefficient_identity (P : PsiTheory) (σ : ℝ) (hσ : 0 < σ)
    (hσρ : σ < Real.log kernelReferenceRadius) (j : ℕ) (hj : 1 ≤ j)
    (d : List ℕ) (pivot : ℕ) (z : ℂ) (hz : z ∈ kernelReferenceDomain) :
    fullLinearCoefficient P z d pivot j = PowerSeries.coeff j
      (ComplexCanonical.mergerSeries kernelReferenceRoot z (completeComplexJet P z)
        d[pivot]! (d.eraseIdx pivot)+
       ComplexCanonical.nonseparatingSeries kernelReferenceRoot z (completeComplexJet P z)
        d[pivot]! (d.eraseIdx pivot)) := by
  rw [map_add,actual_merger_coefficient_allocations P σ hσ hσρ z hz d pivot j hj,
    actual_nonseparating_coefficient_allocations P σ hσ hσρ z hz d pivot j hj]
  unfold fullLinearCoefficient
  simp only [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs <;>simp

end WP.HigherOrder.V5

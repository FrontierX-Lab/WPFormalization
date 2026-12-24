import Papers.WP.Proof.HigherOrder.V5ComplexPathShiftSum

noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining2

def unshiftedMergerChildSeries (P : PsiTheory) (z : ℂ) (tail : List ℕ) (t other : ℕ) : PowerSeries ℂ :=
  ComplexCanonical.coefficientSum (fun l => if 1 ≤ t+tail[other]!+l then
    PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*
      ComplexCanonical.formalProfile P kernelReferenceRoot z ((t+tail[other]!+l-1)::tail.eraseIdx other) else 0)

def unshiftedNonseparatingChildSeries (P : PsiTheory) (z : ℂ) (tail : List ℕ) (t : ℕ) : PowerSeries ℂ :=
  ComplexCanonical.coefficientSum (fun l => PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*
    ∑ u ∈ Finset.range (t+l-1), ComplexCanonical.formalProfile P kernelReferenceRoot z (u::(t+l-2-u)::tail))

lemma unshiftedMergerChildSeries_coeff (P : PsiTheory) (z : ℂ) (tail : List ℕ) (t other k : ℕ) :
    PowerSeries.coeff k (unshiftedMergerChildSeries P z tail t other) = mergerChildSum P z tail t k other := by
  unfold unshiftedMergerChildSeries mergerChildSum ComplexCanonical.coefficientSum
  rw [PowerSeries.coeff_mk]
  congr 1
  funext l
  unfold mergerChildSummand
  split_ifs with hl <;>simp only [hl,ite_true,ite_false,PowerSeries.coeff_C_mul,ComplexCanonical.formalProfile,PowerSeries.coeff_mk,map_zero]

lemma unshiftedNonseparatingChildSeries_coeff (P : PsiTheory) (z : ℂ) (tail : List ℕ) (t k : ℕ) :
    PowerSeries.coeff k (unshiftedNonseparatingChildSeries P z tail t) = nonseparatingChildSum P z tail t k := by
  simp only [unshiftedNonseparatingChildSeries,nonseparatingChildSum,nonseparatingChildSummand,
    ComplexCanonical.coefficientSum,PowerSeries.coeff_mk,PowerSeries.coeff_C_mul,map_sum,
    ComplexCanonical.formalProfile]

lemma complex_shift_mul_constant (c w : ℂ) (f : PowerSeries ℂ) :
    ComplexCanonical.complexityShift c (PowerSeries.C w*f) =
      PowerSeries.C w*ComplexCanonical.complexityShift c f := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' (ComplexCanonical.shiftVariable_constant c)
  unfold ComplexCanonical.complexityShift
  rw [PowerSeries.subst_mul hsub,PowerSeries.subst_C]
  rfl

lemma complex_shift_finset_sum {α : Type*} (c : ℂ) (s : Finset α) (f : α → PowerSeries ℂ) :
    ComplexCanonical.complexityShift c (∑ i ∈ s, f i) =
      ∑ i ∈ s, ComplexCanonical.complexityShift c (f i) := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' (ComplexCanonical.shiftVariable_constant c)
  unfold ComplexCanonical.complexityShift
  rw [←PowerSeries.coe_substAlgHom hsub,map_sum]

lemma shifted_actual_merger_child_series (P : PsiTheory) (σ : ℝ) (hσ : 0 < σ)
    (hσρ : σ < Real.log kernelReferenceRadius) (z : ℂ) (hz : z ∈ kernelReferenceDomain)
    (tail : List ℕ) (t other : ℕ) (hother : other < tail.length) :
    ComplexCanonical.coefficientSum (fun l => if 1 ≤ t+tail[other]!+l then
      PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*
        ComplexCanonical.complexityShift 1 (ComplexCanonical.formalProfile P kernelReferenceRoot z
          ((t+tail[other]!+l-1)::tail.eraseIdx other)) else 0) =
      ComplexCanonical.complexityShift 1 (unshiftedMergerChildSeries P z tail t other) := by
  have hs := (actual_path_child_norm_summable P σ hσ hσρ).1 tail t
  unfold unshiftedMergerChildSeries
  rw [complex_shift_coefficient_sum 1 _ (by
    intro k
    have hh := (hs k other hother z hz).of_norm
    convert hh using 1
    funext l
    unfold mergerChildSummand
    split_ifs <;>simp only [PowerSeries.coeff_C_mul,ComplexCanonical.formalProfile,PowerSeries.coeff_mk,map_zero])]
  congr 1
  funext l
  split_ifs
  · exact (complex_shift_mul_constant _ _ _).symm
  · have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' (ComplexCanonical.shiftVariable_constant (1:ℂ))
    unfold ComplexCanonical.complexityShift
    rw [←PowerSeries.coe_substAlgHom hsub,map_zero]

lemma shifted_actual_nonseparating_child_series (P : PsiTheory) (σ : ℝ) (hσ : 0 < σ)
    (hσρ : σ < Real.log kernelReferenceRadius) (z : ℂ) (hz : z ∈ kernelReferenceDomain)
    (tail : List ℕ) (t : ℕ) :
    ComplexCanonical.coefficientSum (fun l => PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*
      ∑ u ∈ Finset.range (t+l-1), ComplexCanonical.complexityShift 1
        (ComplexCanonical.formalProfile P kernelReferenceRoot z (u::(t+l-2-u)::tail))) =
      ComplexCanonical.complexityShift 1 (unshiftedNonseparatingChildSeries P z tail t) := by
  have hs := (actual_path_child_norm_summable P σ hσ hσρ).2 tail t
  unfold unshiftedNonseparatingChildSeries
  rw [complex_shift_coefficient_sum 1 _ (by
    intro k
    have hh := (hs k z hz).of_norm
    convert hh using 1
    funext l
    simp [nonseparatingChildSummand,ComplexCanonical.formalProfile])]
  congr 1
  funext l
  rw [complex_shift_mul_constant,complex_shift_finset_sum]

end WP.HigherOrder.V5

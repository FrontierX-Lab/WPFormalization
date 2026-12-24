import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLiftedPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourTransform

/-! The actual odd coefficients in κψ coordinates and their exact low-genus normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut
open Leading

namespace Cutting


variable {g n : ℕ}

theorem coeff_kappa (d : Fin n → ℕ) (h : WP.Stable g n) (hd : ∑ i, d i ≤ WP.dimension g n) :
    coeff g d = (∏ i, (WP.oddFactorial (d i) : ℝ)) *
      (2 * Real.pi ^ 2) ^ WP.deficit g (List.ofFn d) * geometricKappaSum g (List.ofFn d) := by
  rw [coeff,ite_eq_left ⟨h,hd⟩]
  simp only [cohomologyData_transform g n d h hd,WP.deficit,List.length_ofFn,List.sum_ofFn]

theorem bracket_low (P : WP.PsiTheory) (hg : g ≤ 1) (d : Fin n → ℕ)
    (h : WP.Stable g n) (hd : ∑ i, d i ≤ WP.dimension g n) :
    geometricBracket (cohomologyData g n) d = WP.mixedBracket P g (List.ofFn d) := by
  have hm := mixed_transform P g (List.ofFn d)
    (by simpa only [List.length_ofFn] using h)
    (by simpa only [List.sum_ofFn,List.length_ofFn] using hd)
  have hd₀ : (4 : ℝ) ^ (List.ofFn d).sum * (2 * Real.pi ^ 2) ^ WP.deficit g (List.ofFn d)
      ≠ 0 := by positivity
  have he := (div_eq_iff hd₀).mp hm
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,List.sum_ofFn] at he
  rw [coeff_scale,coeff_kappa d h hd,geometricKappaSum_low_genus hg P,he,kappaPsiSum]
  ring

theorem low_value (P : WP.PsiTheory) (hg : g ≤ 1) (h : WP.Stable g n) (L : Fin n → ℝ) :
    boundaryValue g n L = WP.boundaryVolumeModel P g n L := by
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [bracket_low P hg d h ((WP.mem_degreeTuples_iff _ _ _).mp hd)]


theorem coeff_low (P : WP.PsiTheory) (hg : g ≤ 1) (d : Fin n → ℕ) :
    coeff g d =
      4 ^ WP.deficit g (List.ofFn d) * WP.normalized P g (List.ofFn d) 0 := by
  by_cases hs : WP.Stable g n
  · by_cases hd : ∑ i, d i ≤ WP.dimension g n
    · have e := bracket_low P hg d hs hd
      rw [coeff_scale,WP.mixedBracket_eq_scaled_normalized_zero,List.length_ofFn] at e
      rw [WP.deficit,List.sum_ofFn,List.length_ofFn]
      apply mul_right_cancel₀ (show (4 : ℝ) ^ (∑ i, d i) ≠ 0 by positivity)
      rw [e,mul_right_comm,← pow_add,Nat.sub_add_cancel hd]
    · rw [WP.normalized_excess P g _ _ (by
        rw [List.length_ofFn,List.sum_ofFn]
        exact lt_of_not_ge hd)]
      simp [coeff,hd]
  rw [WP.normalized_unstable P g _ _ (by simpa using hs)]
  simp [coeff,hs]

end Cutting
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

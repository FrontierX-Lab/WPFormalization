import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSingle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNumberContinuation

/-! Remove the one-mark normalizations on the same actual and numerical fibres. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials

variable (P : PsiTheory)

theorem raw_gap (g : ℕ) (d : List ℕ) :
    geometricKappaSum g d - kappaPsiSum P g d = mixedGap P g d (deficit g d) := by
  rw [geometricKappaSum,kappaPsiSum,← Finset.sum_sub_distrib]
  simp only [mixedGap,signed,defect,sub_mul]
  rfl

theorem bracket_gap {g n : ℕ} (d : Fin n → ℕ) (h : Stable g n)
    (hd : ∑ i, d i ≤ dimension g n) :
    geometricBracket (cohomologyData g n) d - mixedBracket P g (List.ofFn d) =
      (∏ i, (oddFactorial (d i) : ℝ)) * (2 * Real.pi ^ 2) ^ deficit g (List.ofFn d) *
        (4 : ℝ) ^ (∑ i, d i) * mixedGap P g (List.ofFn d) (deficit g (List.ofFn d)) := by
  have hm := mixed_transform P g (List.ofFn d)
    (by simpa only [List.length_ofFn] using h)
    (by simpa only [List.sum_ofFn,List.length_ofFn] using hd)
  have hd₀ : (4 : ℝ) ^ (List.ofFn d).sum * (2 * Real.pi ^ 2) ^ deficit g (List.ofFn d)
      ≠ 0 := by positivity
  have he := (div_eq_iff hd₀).mp hm
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,List.sum_ofFn] at he
  rw [coeff_scale,coeff_kappa d h hd,he,← raw_gap,kappaPsiSum]
  ring

theorem one_term {g : ℕ} (d : Fin 1 → ℕ) (h : Stable g 1)
    (hd : ∑ i, d i ≤ dimension g 1) (L : Fin 1 → ℝ) :
    (geometricBracket (cohomologyData g 1) d - mixedBracket P g (List.ofFn d)) *
        (∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) =
      (2 * Real.pi ^ 2) ^ (dimension g 1 - d 0) *
        ((L 0 ^ 2 / 2) ^ (d 0) / (d 0).factorial) *
        mixedGap P g [d 0] (dimension g 1 - d 0) := by
  have ho : (oddFactorial (d 0) : ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero _
  rw [bracket_gap P d h hd, Fin.prod_univ_one, Fin.prod_univ_one, Fin.sum_univ_one,
    Numerical.even_scale]
  rw [deficit, List.sum_ofFn, Fin.sum_univ_one, List.length_ofFn, List.ofFn_succ,
    List.ofFn_zero, pow_mul, div_pow]
  field_simp

theorem one_gap {g : ℕ} (h : Stable g 1) (L : Fin 1 → ℝ) :
    boundaryValue g 1 L - boundaryVolumeModel P g 1 L =
      ∑ k ∈ Finset.range (dimension g 1 + 1),
        (2 * Real.pi ^ 2) ^ (dimension g 1 - k) * ((L 0 ^ 2 / 2) ^ k / k.factorial) *
          mixedGap P g [k] (dimension g 1 - k) := by
  rw [boundaryValue, boundaryVolumeModel, ← Finset.sum_sub_distrib]
  refine Finset.sum_bij' (fun d _ => d 0) (fun n _ _ => n) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    rw [mem_degreeTuples_iff, Fin.sum_univ_one] at hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hd)
  · intro d hd
    rw [mem_degreeTuples_iff, Fin.sum_univ_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  · intro d _
    funext i
    exact congrArg d (Subsingleton.elim (0 : Fin 1) i)
  · intro d _
    rfl
  · intro d hd
    rw [← sub_mul]
    exact one_term P d h ((mem_degreeTuples_iff _ _ _).mp hd) L

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

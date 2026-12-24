import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicOneGap

/-! The mixed discrepancy on a single nonzero length axis, with any number of cusps. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials

variable (P : PsiTheory) {g n : ℕ}

private theorem single_axis_term (d : Fin (n + 1) → ℕ) (h : Stable g (n + 1))
    (hd : ∑ i, d i ≤ dimension g (n + 1)) (hz : ∀ i : Fin n, d i.succ = 0) (x : ℝ) :
    (geometricBracket (cohomologyData g (n + 1)) d - mixedBracket P g (List.ofFn d)) *
        (∏ i, (Function.update 0 0 x : Fin (n + 1) → ℝ) i ^ (2 * d i) /
          ((4 : ℝ) ^ d i * (2 * d i + 1).factorial)) =
      (2 * Real.pi ^ 2) ^ (dimension g (n + 1) - d 0) *
        ((x ^ 2 / 2) ^ d 0 / (d 0).factorial) *
        mixedGap P g (d 0 :: List.replicate n 0) (dimension g (n + 1) - d 0) := by
  have ho : (oddFactorial (d 0) : ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero _
  rw [bracket_gap P d h hd, Fin.prod_univ_succ, Fin.prod_univ_succ, deficit,
    List.sum_ofFn, List.length_ofFn, Fin.sum_univ_succ, List.ofFn_succ]
  have hz' : oddFactorial 0 = 1 := by rfl
  simp only [hz, hz', Function.update_self, Nat.cast_one, Finset.prod_const_one,
    Finset.sum_const_zero, add_zero, mul_zero, zero_add, pow_zero, Nat.factorial_one,
    mul_one, div_one, List.ofFn_const]
  rw [Numerical.even_scale, pow_mul, div_pow]
  field_simp

theorem single_axis_gap (h : Stable g (n + 1)) (x : ℝ) :
    boundaryValue g (n + 1) (Function.update 0 0 x) -
      boundaryVolumeModel P g (n + 1) (Function.update 0 0 x) =
      ∑ k ∈ Finset.range (dimension g (n + 1) + 1),
        (2 * Real.pi ^ 2) ^ (dimension g (n + 1) - k) * ((x ^ 2 / 2) ^ k / k.factorial) *
          mixedGap P g (k :: List.replicate n 0) (dimension g (n + 1) - k) := by
  classical
  rw [boundaryValue, boundaryVolumeModel, ← Finset.sum_sub_distrib]
  let S := (degreeTuples g (n + 1)).filter (fun d => ∀ i : Fin n, d i.succ = 0)
  rw [← Finset.sum_subset (show S ⊆ degreeTuples g (n + 1) from Finset.filter_subset _ _)]
  · refine Finset.sum_bij' (fun d _ => d 0)
      (fun k _ => Fin.cons k (fun _ : Fin n => 0)) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd,hz⟩ := Finset.mem_filter.mp hd
      rw [mem_degreeTuples_iff, Fin.sum_univ_succ] at hd
      simpa [hz] using hd
    · intro k hk
      simp [S, mem_degreeTuples_iff, Fin.sum_univ_succ, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
    · intro d hd
      have hz := (Finset.mem_filter.mp hd).2
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact (hz i).symm
    · intro k _
      rfl
    · intro d hd
      obtain ⟨hd,hz⟩ := Finset.mem_filter.mp hd
      rw [← sub_mul]
      exact single_axis_term P d h ((mem_degreeTuples_iff _ _ _).mp hd) hz x
  · intro d hd hn
    obtain ⟨i,hi⟩ := not_forall.mp (fun hz => hn (Finset.mem_filter.mpr ⟨hd,hz⟩))
    rw [← sub_mul, Finset.prod_eq_zero (Finset.mem_univ i.succ), mul_zero]
    simp [zero_pow (Nat.mul_ne_zero (by decide : 2 ≠ 0) hi)]

theorem single_axis_physical_gap (h : Stable g (n + 1)) (x : ℝ) (hx : 0 ≤ x) :
    boundaryValue g (n + 1) (Function.update 0 0 x) -
      (actualWPModuliMeasure g (n + 1) (Function.update 0 0 x) Set.univ).toReal =
      ∑ k ∈ Finset.range (dimension g (n + 1) + 1),
        (2 * Real.pi ^ 2) ^ (dimension g (n + 1) - k) * ((x ^ 2 / 2) ^ k / k.factorial) *
          mixedGap P g (k :: List.replicate n 0) (dimension g (n + 1) - k) := by
  rw [Numerical.volume P (Nat.succ_pos n) h _ (by
    intro i
    by_cases hi : i = 0
    · simpa [hi] using hx
    · simp [Function.update_of_ne hi]), single_axis_gap P h x]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

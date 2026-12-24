import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextInverseRow

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External

def scaledChild (P : PsiTheory) (g : ℕ) (a : List ℕ) (m : ℕ) : ℝ :=
  normalizedChildren P g (dimension g (a.length + 1) - a.sum - m)
    (a.map Int.ofNat) 0 / (Real.pi ^ 2 / 2) ^ m

theorem scaled_forward (P : PsiTheory) {g : ℕ} (a : List ℕ) (p m : ℕ)
    (hh : 2 ≤ complexity g (a.length + 1))
    (hd : p + a.sum + m = dimension g (a.length + 1)) :
    forwardRow (scaledChild P g a) m =
      (oddFactorial p : ℝ) * (a.map (fun k => (oddFactorial k : ℝ))).prod *
        kappaPsiSum P g (p :: a) := by
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) y₀ := ⟨le_rfl, y₀_pos.le⟩
  have hs : Stable g (p :: a).length := by
    unfold Stable
    unfold complexity at hh
    simp only [List.length_cons]
    omega
  have hdim : (p :: a).sum ≤ dimension g (p :: a).length := by
    simp only [List.sum_cons, List.length_cons]; omega
  have hd' : deficit g (p :: a) = m := by
    simp only [deficit, List.sum_cons, List.length_cons]; omega
  have h := normalized_positive_convolution P g p a 0 hh (by simpa using hdim) h₀
  rw [normalized_kappa_zero P g _ hs hdim, hd'] at h
  simp only [List.map_cons, List.prod_cons] at h
  apply mul_left_cancel₀ (show (Real.pi ^ 2 / 2) ^ m ≠ 0 by positivity)
  rw [h, forwardRow, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun j => theta 0 j *
      normalizedChildren P g (p + j) (a.map Int.ofNat) 0) (m + 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : dimension g (a.length + 1) - a.sum - j = p + (m - j) := by omega
  rw [Nat.add_sub_cancel, theta_rational, scaledChild, he]
  have hx : (Real.pi ^ 2 / 2) ^ m =
      (Real.pi ^ 2 / 2) ^ (m - j) * (Real.pi ^ 2 / 2) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj']
  rw [hx]
  field_simp

theorem mixedJ_rational_row (P : PsiTheory) {g : ℕ} (hg : 2 ≤ g)
    (k m : ℕ) (hd : k + m = 3 * g - 2) :
    mixedJ P g k = (m.factorial : ℝ) * forwardRow (scaledChild P g []) m / oddFactorial k := by
  rw [scaled_forward P [] k m (by simp [complexity]; omega)
      (by simp only [dimension, List.length_nil, List.sum_nil]; omega),
    numeric P g k (by omega) (by omega), show 3 * g - 2 - k = m by omega]
  simp only [List.map_nil, List.prod_nil, mul_one]
  have hp : (oddFactorial k : ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero _
  field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

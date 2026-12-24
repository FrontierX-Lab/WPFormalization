import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticJet

/-! The fourth-order coefficient after removing the long backgrounds. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

theorem quad (P : PsiTheory) (g : ℕ) (hg : 3 ≤ g) (a : ℝ) :
    ∑ l ∈ (backgrounds (3*g-3)).filter (fun l => (∑ i, l i) ≤ 4), entry P g 4 a l = 0 := by
  have h := congrArg (fun p => (line a p).coeff 4) (cancel_backgrounds P g hg)
  simp only [map_sum,map_zero,finsetSum_coeff,line_term,coeff_zero] at h
  rw [← h]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l hl hx
  have he : ¬ (∑ i, l i) ≤ 4 := fun ht => hx (Finset.mem_filter.mpr ⟨hl,ht⟩)
  simp [entry,pick,he]

def second (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | i+2 => -next a i - ((i+2 : ℕ) : ℝ) * second a (i+1)

theorem second_mul (p q : Poly) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 +
      p.coeff 2 * q.coeff 0 := by
  have h : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  simp [coeff_mul,h,add_assoc]

theorem leaf_second (a : ℝ) (i : ℕ) : (leaf a i).coeff 2 = second a i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [leaf,second]
  | one => simp [leaf,second,coeff_one]
  | more i _ ih =>
    rw [leaf,second,coeff_sub,second_mul,second_mul,ih,leaf_next]
    simp [Polynomial.coeff_X]

theorem factor_second (a : ℝ) (i : ℕ) : (factor a i 1).coeff 2 = second a i := by
  simp [factor,leaf_second]

theorem factor_second_two (a : ℝ) (i : ℕ) :
    (factor a i 2).coeff 2 = initial a i * second a i + (1/2 : ℝ) * next a i ^ 2 := by
  rw [factor,pow_two,coeff_C_mul,second_mul,leaf_init,leaf_next,leaf_second]
  norm_num [Nat.factorial]
  ring

theorem factor_three (a : ℝ) (i : ℕ) :
    (factor a i 3).coeff 1 = (1 / 2 : ℝ) * initial a i ^ 2 * next a i := by
  rw [factor,pow_succ,pow_two,coeff_C_mul,next_mul,next_mul,init_mul,leaf_init,leaf_next]
  norm_num [Nat.factorial]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

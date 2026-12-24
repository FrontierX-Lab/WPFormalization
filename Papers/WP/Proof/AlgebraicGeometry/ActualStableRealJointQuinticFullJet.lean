import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticLongJet

/-! Coefficients through order six of the measured two-variable kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

theorem full (P : PsiTheory) (g : ℕ) (hg : 3 ≤ g) (n : ℕ) (hn : n ≤ 6) (a : ℝ) :
    ∑ l ∈ (backgrounds (3*g-3)).filter (fun l => (∑ i, l i) ≤ 6), entry P g n a l = 0 := by
  have h := congrArg (fun p => (line a p).coeff n) (cancel_backgrounds P g hg)
  simp only [map_sum,map_zero,finsetSum_coeff,line_term,coeff_zero] at h
  rw [← h]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro l hl hx
  have he : ¬ (∑ i, l i) ≤ n := fun ht =>
    hx (Finset.mem_filter.mpr ⟨hl,ht.trans hn⟩)
  simp [entry,pick,he]

def third (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | i+2 => -second a i - ((i+2 : ℕ) : ℝ) * third a (i+1)

theorem third_mul (p q : Poly) :
    (p * q).coeff 3 =
      p.coeff 0 * q.coeff 3 +
      p.coeff 1 * q.coeff 2 +
      p.coeff 2 * q.coeff 1 +
      p.coeff 3 * q.coeff 0 := by
  have h : Finset.HasAntidiagonal.antidiagonal (3 : ℕ) =
      {(0,3),(1,2),(2,1),(3,0)} := by decide
  simp [coeff_mul,h,add_assoc]

theorem leaf_third (a : ℝ) (i : ℕ) : (leaf a i).coeff 3 = third a i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [leaf,third]
  | one => simp [leaf,third,coeff_one]
  | more i _ ih =>
    rw [leaf,third,coeff_sub,third_mul,third_mul,ih,leaf_second]
    simp [Polynomial.coeff_X]

def fourth (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | i+2 => -third a i - ((i+2 : ℕ) : ℝ) * fourth a (i+1)

theorem fourth_mul (p q : Poly) :
    (p * q).coeff 4 =
      p.coeff 0 * q.coeff 4 +
      p.coeff 1 * q.coeff 3 +
      p.coeff 2 * q.coeff 2 +
      p.coeff 3 * q.coeff 1 +
      p.coeff 4 * q.coeff 0 := by
  have h : Finset.HasAntidiagonal.antidiagonal (4 : ℕ) =
      {(0,4),(1,3),(2,2),(3,1),(4,0)} := by decide
  simp [coeff_mul,h,add_assoc]

theorem leaf_fourth (a : ℝ) (i : ℕ) : (leaf a i).coeff 4 = fourth a i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [leaf,fourth]
  | one => simp [leaf,fourth,coeff_one]
  | more i _ ih =>
    rw [leaf,fourth,coeff_sub,fourth_mul,fourth_mul,ih,leaf_third]
    simp [Polynomial.coeff_X]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

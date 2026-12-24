import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticShort

/-! Low coefficients of a normalized insertion and a pair of insertions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Universal Polynomial

def initial (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => 1 - a
  | i+2 => -((i+2 : ℕ) : ℝ) * initial a (i+1)

def next (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | i+2 => -initial a i - ((i+2 : ℕ) : ℝ) * next a (i+1)

theorem init_mul (p q : Poly) : (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [coeff_mul]

theorem next_mul (p q : Poly) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  have h : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
  simp [coeff_mul,h]

theorem leaf_init (a : ℝ) (i : ℕ) : (leaf a i).coeff 0 = initial a i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [leaf,initial]
  | one => simp [leaf,initial]
  | more i _ ih =>
    rw [leaf,initial,coeff_sub,init_mul,init_mul,ih]
    simp
    ring

theorem leaf_next (a : ℝ) (i : ℕ) : (leaf a i).coeff 1 = next a i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [leaf,next]
  | one => simp [leaf,next,coeff_one]
  | more i _ ih =>
    rw [leaf,next,coeff_sub,next_mul,next_mul,ih,leaf_init]
    simp

theorem factor_init (a : ℝ) (i k : ℕ) :
    (factor a i k).coeff 0 = 1 / (k.factorial : ℝ) * initial a i ^ k := by
  rw [factor,coeff_C_mul]
  congr 1
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,pow_succ,init_mul,ih,leaf_init]

theorem factor_next (a : ℝ) (i : ℕ) : (factor a i 1).coeff 1 = next a i := by
  simp [factor,leaf_next]

theorem factor_two (a : ℝ) (i : ℕ) :
    (factor a i 2).coeff 1 = initial a i * next a i := by
  rw [factor,pow_two,coeff_C_mul,next_mul,leaf_init,leaf_next]
  norm_num [Nat.factorial]
  ring

theorem reverse (P : PsiTheory) (g : ℕ) (d : List ℕ) :
    signed P g d = defect P g (d.reverse.map Int.ofNat) :=
  defect_perm P g _ _ ((List.reverse_perm d).symm.map _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

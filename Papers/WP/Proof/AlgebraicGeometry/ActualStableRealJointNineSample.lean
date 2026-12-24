import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineEntries

/-! Specializing the measured polynomial at two real arguments. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

open Universal

def sample (x y : ℝ) : Polynomial (Polynomial ℝ) →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom x) y

private theorem sample_C (x y : ℝ) (p : Polynomial ℝ) :
    sample x y (Polynomial.C p) = p.eval x :=
  Polynomial.eval₂_C _ _

def recK (x y : ℝ) : ℕ → ℝ
  | 0 => y
  | 1 => x - y
  | i+2 => -x * recK x y i - ((i+2 : ℕ) : ℝ) * recK x y (i+1)

private theorem sample_kernel (x y : ℝ) (i : ℕ) :
    sample x y (kernel i) = recK x y i := by
  have he : sample x y Polynomial.X = y := Polynomial.eval₂_X _ _
  induction i using Nat.twoStepInduction with
  | zero => rw [kernel,he,recK]
  | one => rw [kernel,map_sub,sample_C,Polynomial.eval_X,he,recK]
  | more i ih jh =>
    rw [kernel,map_sub,map_mul,map_neg,sample_C,Polynomial.eval_X,map_mul,map_natCast,
      ih,jh,recK]

def factor (x y : ℝ) (i k : ℕ) := 1 / (k.factorial : ℝ) * recK x y i ^ k

private theorem sample_factor (x y : ℝ) (i k : ℕ) :
    sample x y (atomPoly i k) = factor x y i k := by
  rw [atomPoly,map_mul,sample_C,Polynomial.eval_C,map_pow,sample_kernel,factor]

private theorem factor_zero (x y : ℝ) (i : ℕ) : factor x y i 0 = 1 := by
  simp [factor]

def evaluate (v : List ℕ → ℝ) (x y : ℝ) : ℝ :=
  v [2,2,2,2,2,2,2,2,2] * (factor x y 0 9) +
  v [2,2,2,2,2,2,2,3] * (factor x y 0 7 * factor x y 1 1) +
  v [2,2,2,2,2,2,4] * (factor x y 0 6 * factor x y 2 1) +
  v [2,2,2,2,2,3,3] * (factor x y 0 5 * factor x y 1 2) +
  v [2,2,2,2,2,5] * (factor x y 0 5 * factor x y 3 1) +
  v [2,2,2,2,3,4] * (factor x y 0 4 * factor x y 1 1 * factor x y 2 1) +
  v [2,2,2,2,6] * (factor x y 0 4 * factor x y 4 1) +
  v [2,2,2,3,3,3] * (factor x y 0 3 * factor x y 1 3) +
  v [2,2,2,3,5] * (factor x y 0 3 * factor x y 1 1 * factor x y 3 1) +
  v [2,2,2,4,4] * (factor x y 0 3 * factor x y 2 2) +
  v [2,2,2,7] * (factor x y 0 3 * factor x y 5 1) +
  v [2,2,3,3,4] * (factor x y 0 2 * factor x y 1 2 * factor x y 2 1) +
  v [2,2,3,6] * (factor x y 0 2 * factor x y 1 1 * factor x y 4 1) +
  v [2,2,4,5] * (factor x y 0 2 * factor x y 2 1 * factor x y 3 1) +
  v [2,2,8] * (factor x y 0 2 * factor x y 6 1) +
  v [2,3,3,3,3] * (factor x y 0 1 * factor x y 1 4) +
  v [2,3,3,5] * (factor x y 0 1 * factor x y 1 2 * factor x y 3 1) +
  v [2,3,4,4] * (factor x y 0 1 * factor x y 1 1 * factor x y 2 2) +
  v [2,3,7] * (factor x y 0 1 * factor x y 1 1 * factor x y 5 1) +
  v [2,4,6] * (factor x y 0 1 * factor x y 2 1 * factor x y 4 1) +
  v [2,5,5] * (factor x y 0 1 * factor x y 3 2) +
  v [2,9] * (factor x y 0 1 * factor x y 7 1) +
  v [3,3,3,4] * (factor x y 1 3 * factor x y 2 1) +
  v [3,3,6] * (factor x y 1 2 * factor x y 4 1) +
  v [3,4,5] * (factor x y 1 1 * factor x y 2 1 * factor x y 3 1) +
  v [3,8] * (factor x y 1 1 * factor x y 6 1) +
  v [4,4,4] * (factor x y 2 3) +
  v [4,7] * (factor x y 2 1 * factor x y 5 1) +
  v [5,6] * (factor x y 3 1 * factor x y 4 1) +
  v [10] * (factor x y 8 1)

private theorem summed (P : PsiTheory) (x y : ℝ) :
    ((entries.map (fun l => signed P 4 (backgroundDegrees l) *
      ∏ i, factor x y i.val (l i))).sum) = 0 := by
  have h := cancel_backgrounds P 4 (by decide)
  change ∑ l ∈ backgrounds 9, term P 4 l = 0 at h
  have hv := congrArg (sample x y) h
  rw [map_sum,map_zero,backgrounds_nine,List.sum_toFinset _ entries_nodup] at hv
  simpa only [term,map_mul,sample_C,Polynomial.eval_C,map_prod,sample_factor] using hv

set_option maxHeartbeats 6000000 in
-- Normalize nine coordinates in every row of the complete finite background list.
set_option maxRecDepth 8192 in
theorem evaluate_zero (P : PsiTheory) (x y : ℝ) :
    evaluate (signed P 4) x y = 0 := by
  have he := summed P x y
  simp only [entries,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Fin.prod_univ_succ,Fin.val_zero,Fin.val_succ,Finset.univ_eq_empty,
    Finset.prod_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,factor_zero,
    mul_one,one_mul] at he
  simp only [evaluate,add_assoc,mul_assoc]
  exact he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

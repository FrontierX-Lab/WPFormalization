import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextMassPositive

/-! Propagate one-point minors from the finite inverse-kernel recurrence. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

def F (g : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ Finset.range (3 * g + 1), realCoeff (barK 0) j * f (k + j)

def q (P : PsiTheory) (g k : ℕ) := normalized P g [k] 0

def W (P : PsiTheory) (g : ℕ) := F g (q P g)

def drift (P : PsiTheory) (g k : ℕ) :=
  ∑ j ∈ Finset.range (3 * g + 1), (j : ℝ) * realCoeff (barK 0) j * q P g (k + j)

def pair (P : PsiTheory) (g i v : ℕ) :=
  F g (fun a => F g (fun b => normalized P g [a,b] 0) v) i

def G (P : PsiTheory) (g i v : ℕ) :=
  (pair P g i v - (2 * ((i : ℝ) + v) - 1) * W P g (i + v - 1) -
    2 * drift P g (i + v - 1)) / 2

theorem pair_symm (P : PsiTheory) (g i v : ℕ) :
    pair P g i v = pair P g v i := by
  simp only [pair,F,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [normalized_perm P g (List.Perm.swap (v + j) (i + k) []) 0,mul_left_comm]

theorem G_symm (P : PsiTheory) (g i v : ℕ) : G P g i v = G P g v i := by
  rw [G,G,pair_symm,add_comm (i : ℝ),add_comm i v]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Progression

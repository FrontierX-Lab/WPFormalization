import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextValidFour
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefPropRestoreJets

/-! Cancel the linear one-point contribution before restoring the projected row. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

theorem shifted_Y {g i v : ℕ} (hv : 1 ≤ v) (ht : i + v ≤ 3 * g - 1) :
    Y P g i v = (2 * ((i : ℝ) + v) - 1) * q P g (i + v - 1) +
      2 * recoverAt (3 * g - 1 - v) i (fun j => Progression.G P g j v) := by
  let f (a : ℕ) := (2 * ((a : ℝ) + v) - 1) * q P g (a + v - 1)
  have he (a : ℕ) : F g f a =
      (2 * ((a : ℝ) + v) - 1) * Progression.W P g (a + v - 1) +
        2 * drift P g (a + v - 1) := by
    simp only [Progression.W,F,drift,f,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show a + j + v - 1 = a + v - 1 + j by omega,Nat.cast_add]
    ring
  have hf := recover_F (g := g) (n := 3 * g - 1 - v) (k := i) (by omega) (by omega) f
    (fun j hj => by unfold f; rw [q_high P (by omega),mul_zero])
  rw [Y_from_G P ht]
  change _ = f i + _
  rw [hf]
  simp only [recoverAt,he,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem genus_three_origin :
    normalized P 3 [0,0] 0 = 2800144027/16721510400 * (Real.pi ^ 2 / 2) ^ 8 := by
  have h := low_zero_proj P (g := 3) (by decide)
  have he : realCoeff (barK 0) 8 = (Real.pi ^ 2 / 2) ^ 8 / 1389404016000 := by
    norm_num [← Bessel.K_base,Bessel.K_coeff,oddFactorial,Finset.prod_range_succ,Nat.factorial]
  simp (disch := decide) only [F,Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    Nat.reduceAdd,low_pair_excess,low_K_vals,edge3,he,mul_zero,add_zero] at h
  linear_combination h

theorem four_bottom :
    Progression.W P 4 0 = 0 ∧ Progression.W P 4 1 = 0 ∧
    Progression.W P 4 2 = 67833961997/802632499200 * (Real.pi ^ 2 / 2) ^ 8 := by
  have hq (g i : ℕ) : normalized P g [i] 0 = q P g i := rfl
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [W_eq]
  norm_num [normalizedChildren,selected,Finset.sum_range_succ,hq,hz,genus_three_origin,
    low_q_one,low_q_two,low_q_three]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

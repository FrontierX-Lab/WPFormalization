import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextThreePairs

/-! Finite projections of the genus-three rows. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression

open WP.External
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

private def stage (f : ℕ → ℝ) (i : ℕ) :=
  f i - ρ / 3 * f (i+1) + ρ^2 / 30 * f (i+2) - ρ^3 / 630 * f (i+3) +
    ρ^4 / 22680 * f (i+4)

private theorem truncate_stage {i : ℕ} (f : ℕ → ℝ)
    (ht : ∀ j, 4 < j → f (i + j) = 0) : F 3 f i = stage f i := by
  rw [F_cut (l := 4) (by decide) f ht]
  norm_num [stage,Finset.sum_range_succ,← Bessel.K_base,Bessel.K_coeff,oddFactorial,
    Finset.prod_range_succ,Nat.factorial]
  ring

private theorem truncate_pair {i v : ℕ} (hi : 2 ≤ i) (hv : 2 ≤ v) :
    pair P 3 i v = stage (fun a => stage (fun b => normalized P 3 [a,b] 0) v) i := by
  have hh (a b : ℕ) (ht : 8 < a + b) : normalized P 3 [a,b] 0 = 0 :=
    normalized_excess P _ _ _ (by simp [dimension]; omega)
  rw [pair,truncate_stage _ (by
    intro j hj
    unfold F
    exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (hh _ _ (by omega)))]
  have he (k : ℕ) (hk : 2 ≤ k) :
      F 3 (fun b => normalized P 3 [k,b] 0) v =
        stage (fun b => normalized P 3 [k,b] 0) v :=
    truncate_stage _ fun j hj => hh _ _ (by omega)
  unfold stage at he ⊢
  dsimp only
  rw [he i hi,he (i+1) (by omega),he (i+2) (by omega),he (i+3) (by omega),he (i+4) (by omega)]

private theorem truncate_W {k : ℕ} (hk : 3 ≤ k) :
    Progression.W P 3 k = stage (q P 3) k :=
  truncate_stage _ fun j hj => q_high P (by omega)

private theorem truncate_drift {k : ℕ} (hk : 3 ≤ k) :
    drift P 3 k = -ρ / 3 * q P 3 (k+1) + ρ^2 / 15 * q P 3 (k+2)
      - ρ^3 / 210 * q P 3 (k+3) + ρ^4 / 5670 * q P 3 (k+4) := by
  have he : drift P 3 k =
      ∑ j ∈ Finset.range 5, (j : ℝ) * realCoeff (barK 0) j * q P 3 (k+j) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by decide))
    intro j _ hj
    rw [Finset.mem_range] at hj
    rw [q_high P (by omega),mul_zero]
  rw [he]
  norm_num [Finset.sum_range_succ,← Bessel.K_base,Bessel.K_coeff,oddFactorial,
    Finset.prod_range_succ,Nat.factorial]
  ring

private theorem excess_three (i v : ℕ) (ht : 8 < i + v) : normalized P 3 [i,v] 0 = 0 :=
  normalized_excess P _ _ _ (by simp [dimension]; omega)

private theorem swap_three (i v : ℕ) (_ht : v < i) :
    normalized P 3 [i,v] 0 = normalized P 3 [v,i] 0 :=
  normalized_perm P _ (List.Perm.swap _ _ []) _

theorem three_G_22 : Progression.G P 3 2 2 = 11867/527466 * Progression.W P 3 3 := by
  rw [Progression.G,truncate_pair P (by decide) (by decide)]
  simp (disch := decide) only [truncate_W,truncate_drift,stage,Nat.reduceAdd,Nat.reduceSub,
    excess_three,swap_three,mul_zero,add_zero,sub_zero,
    three_input_3,three_input_4,three_input_5,three_input_6,three_input_7,
    three_input_22,three_input_23,three_input_24,three_input_25,three_input_26,
    three_input_33,three_input_34,three_input_35,three_input_44]
  push_cast
  ring

theorem three_G_23 : Progression.G P 3 2 3 = 311/4396 * Progression.W P 3 4 := by
  rw [Progression.G,truncate_pair P (by decide) (by decide)]
  simp (disch := decide) only [truncate_W,truncate_drift,stage,Nat.reduceAdd,Nat.reduceSub,
    excess_three,swap_three,q_high,mul_zero,add_zero,sub_zero,
    three_input_4,three_input_5,three_input_6,three_input_7,three_input_23,
    three_input_24,three_input_25,three_input_26,three_input_33,three_input_34,
    three_input_35,three_input_44]
  push_cast
  ring

theorem three_G_24 : Progression.G P 3 2 4 = 10784/110407 * Progression.W P 3 5 := by
  rw [Progression.G,truncate_pair P (by decide) (by decide)]
  simp (disch := decide) only [truncate_W,truncate_drift,stage,Nat.reduceAdd,Nat.reduceSub,
    excess_three,q_high,mul_zero,add_zero,sub_zero,
    three_input_5,three_input_6,three_input_7,three_input_24,three_input_25,
    three_input_26,three_input_34,three_input_35,three_input_44]
  push_cast
  ring

theorem three_G_25 : Progression.G P 3 2 5 = 187/1352 * Progression.W P 3 6 := by
  rw [Progression.G,truncate_pair P (by decide) (by decide)]
  simp (disch := decide) only [truncate_W,truncate_drift,stage,Nat.reduceAdd,Nat.reduceSub,
    excess_three,q_high,mul_zero,add_zero,sub_zero,
    three_input_6,three_input_7,three_input_25,three_input_26,three_input_35]
  push_cast
  ring

theorem three_G_26 : Progression.G P 3 2 6 = 1/5 * Progression.W P 3 7 := by
  rw [Progression.G,truncate_pair P (by decide) (by decide)]
  simp (disch := decide) only [truncate_W,truncate_drift,stage,Nat.reduceAdd,Nat.reduceSub,
    excess_three,q_high,mul_zero,add_zero,sub_zero,
    three_input_7,three_input_26]
  push_cast
  ring

theorem three_G_33 : Progression.G P 3 3 3 = 28373/220814 * Progression.W P 3 5 := by
  rw [Progression.G,truncate_pair P (by decide) (by decide)]
  simp (disch := decide) only [truncate_W,truncate_drift,stage,Nat.reduceAdd,Nat.reduceSub,
    excess_three,swap_three,q_high,mul_zero,add_zero,sub_zero,
    three_input_5,three_input_6,three_input_7,three_input_33,three_input_34,
    three_input_35,three_input_44]
  push_cast
  ring

theorem three_G_34 : Progression.G P 3 3 4 = 1151/7436 * Progression.W P 3 6 := by
  rw [Progression.G,truncate_pair P (by decide) (by decide)]
  simp (disch := decide) only [truncate_W,truncate_drift,stage,Nat.reduceAdd,Nat.reduceSub,
    excess_three,q_high,mul_zero,add_zero,sub_zero,
    three_input_6,three_input_7,three_input_34,three_input_35,three_input_44]
  push_cast
  ring

theorem three_G_35 : Progression.G P 3 3 5 = 31/130 * Progression.W P 3 7 := by
  rw [Progression.G,truncate_pair P (by decide) (by decide)]
  simp (disch := decide) only [truncate_W,truncate_drift,stage,Nat.reduceAdd,Nat.reduceSub,
    excess_three,q_high,mul_zero,add_zero,sub_zero,
    three_input_7,three_input_35]
  push_cast
  ring

theorem three_G_44 : Progression.G P 3 4 4 = 201/1430 * Progression.W P 3 7 := by
  rw [Progression.G,truncate_pair P (by decide) (by decide)]
  simp (disch := decide) only [truncate_W,truncate_drift,stage,Nat.reduceAdd,Nat.reduceSub,
    excess_three,q_high,mul_zero,add_zero,sub_zero,
    three_input_7,three_input_44]
  push_cast
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

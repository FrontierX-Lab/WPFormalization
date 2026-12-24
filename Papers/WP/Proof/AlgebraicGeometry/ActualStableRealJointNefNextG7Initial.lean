import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Inverse

/-! Genus 7. Recover the initial values and the one-point row. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem origin_5 :
    normalized P 5 [0,0] 0 = 158075460169843246549 / 9916685054115840000 * ρ ^ 14 := by
  have h := low_zero_proj P (g := 5) (by decide)
  simp (disch := decide) only [F, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, low_pair_excess, low_K_vals, kernel_to_5, kernel_to_6, five_omega_0,
    five_omega_1, mul_zero, add_zero] at h
  linear_combination h

theorem genus6_bottom :
    Progression.W P 6 0 = 0 ∧
    Progression.W P 6 1 = 0 ∧
    Progression.W P 6 2 = 14556650198776356313141 / 1817457915372503040000 * ρ ^ 14 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [W_eq]
  norm_num [normalizedChildren, selected, Finset.sum_range_succ, hq, hz, origin_5, low_q_one,
    low_q_two, low_q_three, low_q_four, low_q_five]
  ring

theorem low_q_genus6 :
    q P 6 0 = 16743767457903956471925072707 / 1108358535110767253913600000 * ρ ^ 16 ∧
    q P 6 1 = 1703316823264422425792827337 / 23090802814807651123200000 * ρ ^ 15 ∧
    q P 6 2 = 49332913571972447851221581 / 139944259483682734080000 * ρ ^ 14 ∧
    q P 6 3 = 16091119126454067694732169 / 9996018534548766720000 * ρ ^ 13 ∧
    q P 6 4 = 119500203966811291070869 / 17087211170168832000 * ρ ^ 12 ∧
    q P 6 5 = 532162304341543318105847 / 18511145434349568000 * ρ ^ 11 ∧
    q P 6 6 = 1026821570866422667723 / 9246326390784000 * ρ ^ 10 ∧
    q P 6 7 = 123240817396813495091 / 308210879692800 * ρ ^ 9 ∧
    q P 6 8 = 45503958285989903239 / 34245653299200 * ρ ^ 8 ∧
    q P 6 9 = 3446124015185857813 / 856141332480 * ρ ^ 7 ∧
    q P 6 10 = 446119609582045837 / 40768634880 * ρ ^ 6 ∧
    q P 6 11 = 177706501943697011 / 6794772480 * ρ ^ 5 ∧
    q P 6 12 = 145212373369830715 / 2717908992 * ρ ^ 4 ∧
    q P 6 13 = 2253844390602805 / 25165824 * ρ ^ 3 ∧
    q P 6 14 = 968734124383025 / 8388608 * ρ ^ 2 ∧
    q P 6 15 = 427026710235125 / 4194304 * ρ ^ 1 ∧
    q P 6 16 = 193039471750125 / 4194304 := by
  simp (disch := decide) only [q_from_W, recoverAt, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4, inverse_5, inverse_6,
    genus6_bottom, genus6_scale, mul_zero, add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

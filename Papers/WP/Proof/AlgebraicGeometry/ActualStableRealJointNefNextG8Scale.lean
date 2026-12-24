import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Jets

/-! Genus 8. Evaluate the one-point denominators by genus splitting. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus8_scale :
    Progression.W P 8 3 = 33031068383509341467912510347178031443 /
      718045326863502947873980416000000 * ρ ^ 19 ∧
    Progression.W P 8 4 = 305630894956925455469124935042546526107 /
      940597387236401522361237504000000 * ρ ^ 18 ∧
    Progression.W P 8 5 = 3692180311002946489599636605623813 / 1868637530269392725606400000 * ρ
      ^ 17 ∧
    Progression.W P 8 6 = 280007282693941428416903032340039647 / 25794525908032401545625600000 *
      ρ ^ 16 ∧
    Progression.W P 8 7 = 93771530500974898058835065597713 / 1705987163229656186880000 * ρ ^ 15 ∧
    Progression.W P 8 8 = 49659675116495529966504934390187 / 191923555863336321024000 * ρ ^ 14 ∧
    Progression.W P 8 9 = 19377815776938714377095714831331 / 17059871632296561868800 * ρ ^ 13 ∧
    Progression.W P 8 10 = 2517870772970474020309842421619 / 541583226422113075200 * ρ ^ 12 ∧
    Progression.W P 8 11 = 72606514245175149514360818731 / 4102903230470553600 * ρ ^ 11 ∧
    Progression.W P 8 12 = 433891417049364406769989 / 6957847019520 * ρ ^ 10 ∧
    Progression.W P 8 13 = 44299542049525341082586093 / 219172181114880 * ρ ^ 9 ∧
    Progression.W P 8 14 = 149629627246105582491778973 / 250482492702720 * ρ ^ 8 ∧
    Progression.W P 8 15 = 3322397281290293553306833 / 2087354105856 * ρ ^ 7 ∧
    Progression.W P 8 16 = 873656821296415715133157 / 231928233984 * ρ ^ 6 ∧
    Progression.W P 8 17 = 2700342065150865249339995 / 347892350976 * ρ ^ 5 ∧
    Progression.W P 8 18 = 130905765133274842866155 / 9663676416 * ρ ^ 4 ∧
    Progression.W P 8 19 = 5161971742463668707575 / 268435456 * ρ ^ 3 ∧
    Progression.W P 8 20 = 33540334808345729989625 / 1610612736 * ρ ^ 2 ∧
    Progression.W P 8 21 = 16424371133306298787625 / 1073741824 * ρ ^ 1 ∧
    Progression.W P 8 22 = 12277353837189093778125 / 2147483648 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz (i : ℕ) : q P 0 i = 0 := normalized_unstable P 0 [i] 0 (by simp [Stable])
  have h3 := rawChild_shell P (g := 8) (m := 19) (t := 1) (by decide) (by decide)
  have h4 := rawChild_shell P (g := 8) (m := 18) (t := 2) (by decide) (by decide)
  have h5 := rawChild_shell P (g := 8) (m := 17) (t := 3) (by decide) (by decide)
  have h6 := rawChild_shell P (g := 8) (m := 16) (t := 4) (by decide) (by decide)
  have h7 := rawChild_shell P (g := 8) (m := 15) (t := 5) (by decide) (by decide)
  have h8 := rawChild_shell P (g := 8) (m := 14) (t := 6) (by decide) (by decide)
  have h9 := rawChild_shell P (g := 8) (m := 13) (t := 7) (by decide) (by decide)
  have h10 := rawChild_shell P (g := 8) (m := 12) (t := 8) (by decide) (by decide)
  have h11 := rawChild_shell P (g := 8) (m := 11) (t := 9) (by decide) (by decide)
  have h12 := rawChild_shell P (g := 8) (m := 10) (t := 10) (by decide) (by decide)
  have h13 := rawChild_shell P (g := 8) (m := 9) (t := 11) (by decide) (by decide)
  have h14 := rawChild_shell P (g := 8) (m := 8) (t := 12) (by decide) (by decide)
  have h15 := rawChild_shell P (g := 8) (m := 7) (t := 13) (by decide) (by decide)
  have h16 := rawChild_shell P (g := 8) (m := 6) (t := 14) (by decide) (by decide)
  have h17 := rawChild_shell P (g := 8) (m := 5) (t := 15) (by decide) (by decide)
  have h18 := rawChild_shell P (g := 8) (m := 4) (t := 16) (by decide) (by decide)
  have h19 := rawChild_shell P (g := 8) (m := 3) (t := 17) (by decide) (by decide)
  have h20 := rawChild_shell P (g := 8) (m := 2) (t := 18) (by decide) (by decide)
  have h21 := rawChild_shell P (g := 8) (m := 1) (t := 19) (by decide) (by decide)
  have h22 := rawChild_shell P (g := 8) (m := 0) (t := 20) (by decide) (by decide)
  simp (disch := decide) only [rawChild, markedPair, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hq, hz, q_high,
    low_pair_swap, low_q_one, low_q_two, low_q_three, low_q_four, low_q_five, low_q_genus6,
    low_q_genus7, genus7_omega_0, genus7_omega_1, genus7_omega_2, genus7_omega_3,
    genus7_omega_4, genus7_omega_5, genus7_omega_6, genus7_omega_7, genus7_omega_8,
    genus7_omega_9, genus7_omega_10, genus7_omega_11, genus7_omega_12, mul_zero, zero_mul,
    zero_add, add_zero]
    at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
  simp (disch := decide) only [W_eq]
  repeat' constructor
  · linear_combination h3 / 2
  · linear_combination h4 / 2
  · linear_combination h5 / 2
  · linear_combination h6 / 2
  · linear_combination h7 / 2
  · linear_combination h8 / 2
  · linear_combination h9 / 2
  · linear_combination h10 / 2
  · linear_combination h11 / 2
  · linear_combination h12 / 2
  · linear_combination h13 / 2
  · linear_combination h14 / 2
  · linear_combination h15 / 2
  · linear_combination h16 / 2
  · linear_combination h17 / 2
  · linear_combination h18 / 2
  · linear_combination h19 / 2
  · linear_combination h20 / 2
  · linear_combination h21 / 2
  · linear_combination h22 / 2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

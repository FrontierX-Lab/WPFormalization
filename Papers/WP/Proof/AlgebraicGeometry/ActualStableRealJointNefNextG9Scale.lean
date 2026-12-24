import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Jets

/-! Genus 9. Evaluate the one-point denominators by genus splitting. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

set_option maxHeartbeats 600000 in
-- The finite splitting sum has a cubic number of terms in this row.
theorem genus9_scale :
    Progression.W P 9 3 = 1397265689095521509688943597330816434517354937 /
      762959484438419094618173111009280000000 * ρ ^ 22 ∧
    Progression.W P 9 4 = 469082813191633259078484480027908849995836797 /
      36028642320703123912524841353216000000 * ρ ^ 21 ∧
    Progression.W P 9 5 = 6922836169742237671943731866593541846869059489 /
      86468741569687497390059619247718400000 * ρ ^ 20 ∧
    Progression.W P 9 6 = 56360838915958746240004579215748847905087541 /
      125974273848612321372464480256000000 * ρ ^ 19 ∧
    Progression.W P 9 7 = 26635832732971966442391396456466981125559 /
      11480908985975148906125721600000 * ρ ^ 18 ∧
    Progression.W P 9 8 = 35593406475180695274590571558936561805979 /
      3157249971143165949184573440000 * ρ ^ 17 ∧
    Progression.W P 9 9 = 361776046663479745654237710719251745091557 /
      7016111046984813220410163200000 * ρ ^ 16 ∧
    Progression.W P 9 10 = 46421664242047506626159737481572381783 / 208812828779309917274112000
      * ρ ^ 15 ∧
    Progression.W P 9 11 = 4033320647454199103390125673144449943 / 4466584572819463471104000 * ρ
      ^ 14 ∧
    Progression.W P 9 12 = 18337066694671126137205780904117053 / 5317362586689837465600 * ρ ^ 13 ∧
    Progression.W P 9 13 = 15704849222300583966004817495004779 / 1272531217327482470400 * ρ ^ 12 ∧
    Progression.W P 9 14 = 468117625287493946497301911980901 / 11361885868995379200 * ρ ^ 11 ∧
    Progression.W P 9 15 = 386467298572362494555525260556849 / 3029836231732101120 * ρ ^ 10 ∧
    Progression.W P 9 16 = 2294452713307671954838095734207 / 6312158816108544 * ρ ^ 9 ∧
    Progression.W P 9 17 = 13628976050902547777037614342401 / 14427791579676672 * ρ ^ 8 ∧
    Progression.W P 9 18 = 221649964460326135505274753745 / 100192997081088 * ρ ^ 7 ∧
    Progression.W P 9 19 = 307121389330824023307095659201 / 66795331387392 * ρ ^ 6 ∧
    Progression.W P 9 20 = 34697789974393164189905629295 / 4174708211712 * ρ ^ 5 ∧
    Progression.W P 9 21 = 141469664176023815586837287405 / 11132555231232 * ρ ^ 4 ∧
    Progression.W P 9 22 = 2439997973075920192865804875 / 154618822656 * ρ ^ 3 ∧
    Progression.W P 9 23 = 4615395125610962740884211375 / 309237645312 * ρ ^ 2 ∧
    Progression.W P 9 24 = 30788056632561725901779375 / 3221225472 * ρ ^ 1 ∧
    Progression.W P 9 25 = 53407853342198912278596875 / 17179869184 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz (i : ℕ) : q P 0 i = 0 := normalized_unstable P 0 [i] 0 (by simp [Stable])
  have h3 := rawChild_shell P (g := 9) (m := 22) (t := 1) (by decide) (by decide)
  have h4 := rawChild_shell P (g := 9) (m := 21) (t := 2) (by decide) (by decide)
  have h5 := rawChild_shell P (g := 9) (m := 20) (t := 3) (by decide) (by decide)
  have h6 := rawChild_shell P (g := 9) (m := 19) (t := 4) (by decide) (by decide)
  have h7 := rawChild_shell P (g := 9) (m := 18) (t := 5) (by decide) (by decide)
  have h8 := rawChild_shell P (g := 9) (m := 17) (t := 6) (by decide) (by decide)
  have h9 := rawChild_shell P (g := 9) (m := 16) (t := 7) (by decide) (by decide)
  have h10 := rawChild_shell P (g := 9) (m := 15) (t := 8) (by decide) (by decide)
  have h11 := rawChild_shell P (g := 9) (m := 14) (t := 9) (by decide) (by decide)
  have h12 := rawChild_shell P (g := 9) (m := 13) (t := 10) (by decide) (by decide)
  have h13 := rawChild_shell P (g := 9) (m := 12) (t := 11) (by decide) (by decide)
  have h14 := rawChild_shell P (g := 9) (m := 11) (t := 12) (by decide) (by decide)
  have h15 := rawChild_shell P (g := 9) (m := 10) (t := 13) (by decide) (by decide)
  have h16 := rawChild_shell P (g := 9) (m := 9) (t := 14) (by decide) (by decide)
  have h17 := rawChild_shell P (g := 9) (m := 8) (t := 15) (by decide) (by decide)
  have h18 := rawChild_shell P (g := 9) (m := 7) (t := 16) (by decide) (by decide)
  have h19 := rawChild_shell P (g := 9) (m := 6) (t := 17) (by decide) (by decide)
  have h20 := rawChild_shell P (g := 9) (m := 5) (t := 18) (by decide) (by decide)
  have h21 := rawChild_shell P (g := 9) (m := 4) (t := 19) (by decide) (by decide)
  have h22 := rawChild_shell P (g := 9) (m := 3) (t := 20) (by decide) (by decide)
  have h23 := rawChild_shell P (g := 9) (m := 2) (t := 21) (by decide) (by decide)
  have h24 := rawChild_shell P (g := 9) (m := 1) (t := 22) (by decide) (by decide)
  have h25 := rawChild_shell P (g := 9) (m := 0) (t := 23) (by decide) (by decide)
  simp (disch := decide) only [rawChild, markedPair, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hq, hz, q_high,
    low_pair_swap, low_q_one, low_q_two, low_q_three, low_q_four, low_q_five, low_q_genus6,
    low_q_genus7, low_q_genus8, genus8_omega_0, genus8_omega_1, genus8_omega_2, genus8_omega_3,
    genus8_omega_4, genus8_omega_5, genus8_omega_6, genus8_omega_7, genus8_omega_8,
    genus8_omega_9, genus8_omega_10, genus8_omega_11, genus8_omega_12, genus8_omega_13,
    genus8_omega_14, genus8_omega_15, genus8_omega_16, mul_zero, zero_mul, zero_add, add_zero]
    at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25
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
  · linear_combination h23 / 2
  · linear_combination h24 / 2
  · linear_combination h25 / 2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

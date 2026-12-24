import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Inverse

/-! Genus 10. Recover the initial values and the one-point row. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem origin_8 :
    normalized P 8 [0,0] 0 = 1555280550084675832665958117816145449023743977 /
      4143293866880859249940356755619840000000 * ρ ^ 23 := by
  have h := low_zero_proj P (g := 8) (by decide)
  simp (disch := decide) only [F, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, low_pair_excess, low_K_vals, kernel_to_5, kernel_to_6, kernel_to_7,
    kernel_to_8, kernel_to_9, genus8_omega_0, genus8_omega_1, genus8_omega_2, genus8_omega_3,
    mul_zero, add_zero] at h
  linear_combination h

theorem genus9_bottom :
    Progression.W P 9 0 = 0 ∧
    Progression.W P 9 1 = 0 ∧
    Progression.W P 9 2 = 168449731997771643405789224845861216924244811253 /
      894951475246265597987117059213885440000000 * ρ ^ 23 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [W_eq]
  norm_num [normalizedChildren, selected, Finset.sum_range_succ, hq, hz, origin_8, low_q_one,
    low_q_two, low_q_three, low_q_four, low_q_five, low_q_genus6, low_q_genus7, low_q_genus8]
  ring

theorem low_q_genus9 :
    q P 9 0 = 5159437039708828932785601936370384365870363104002213 /
      8847627969126927281023406496166812057600000000 * ρ ^ 25 ∧
    q P 9 1 = 15659219993319636496305722057445022971041323785581407 /
      5477103028507145459681156402388978892800000000 * ρ ^ 24 ∧
    q P 9 2 = 37141621313855535998969509210648530423925349634281 /
      2684854425738796793961351177641656320000000 * ρ ^ 23 ∧
    q P 9 3 = 27156071970635999916056608880758683074932464023 /
      416902861139564719559216021372928000000 * ρ ^ 22 ∧
    q P 9 4 = 3451010788517498100394059884273533510719476507 /
      11580635031654575543311556149248000000 * ρ ^ 21 ∧
    q P 9 5 = 927941246645134008944597427372017973158427667 /
      701856668585125790503730675712000000 * ρ ^ 20 ∧
    q P 9 6 = 15322553582846095329545350762378443368792599 / 2699448725327406886552810291200000
      * ρ ^ 19 ∧
    q P 9 7 = 318309595671335297584822367962890370524631 / 13531071304899282639362457600000 * ρ
      ^ 18 ∧
    q P 9 8 = 144372996905055440549689591480535130349153 / 1538147421838978282936074240000 * ρ ^
      17 ∧
    q P 9 9 = 11126733354159826658357529094623918495101 / 30953431089638881854750720000 * ρ ^ 16 ∧
    q P 9 10 = 12131821211914648101161993967799518797 / 9212330681440143409152000 * ρ ^ 15 ∧
    q P 9 11 = 197447879676378841320555047167919393 / 42947928584802533376000 * ρ ^ 14 ∧
    q P 9 12 = 10463442192150558990247345408672681 / 687166857356840534016 * ρ ^ 13 ∧
    q P 9 13 = 865437691548686199584313173821343 / 18179017390392606720 * ρ ^ 12 ∧
    q P 9 14 = 211593485102638682972319362088433 / 1514918115866050560 * ρ ^ 11 ∧
    q P 9 15 = 144636071445464785616529279494771 / 378729528966512640 * ρ ^ 10 ∧
    q P 9 16 = 60919662594104820657471464261249 / 63121588161085440 * ρ ^ 9 ∧
    q P 9 17 = 447223208408253222831788002727 / 200385994162176 * ρ ^ 8 ∧
    q P 9 18 = 116834504594167392920385236255 / 25048249270272 * ρ ^ 7 ∧
    q P 9 19 = 144824666677766052692039518765 / 16698832846848 * ρ ^ 6 ∧
    q P 9 20 = 39113596621772796226227068945 / 2783138807808 * ρ ^ 5 ∧
    q P 9 21 = 13425890086853855138317845055 / 695784701952 * ρ ^ 4 ∧
    q P 9 22 = 833014147137932733119521375 / 38654705664 * ρ ^ 3 ∧
    q P 9 23 = 236474330522167351955466125 / 12884901888 * ρ ^ 2 ∧
    q P 9 24 = 546016759463186526707066875 / 51539607552 * ρ ^ 1 ∧
    q P 9 25 = 53407853342198912278596875 / 17179869184 := by
  simp (disch := decide) only [q_from_W, recoverAt, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4, inverse_5, inverse_6,
    inverse_7, inverse_8, inverse_9, genus9_bottom, genus9_scale, mul_zero, add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

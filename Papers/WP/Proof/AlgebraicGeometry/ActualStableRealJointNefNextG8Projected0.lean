import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Initial

/-! Genus 8. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus7_Y_0 :
    Y P 7 0 1 = 72664200049508147989981672332691597 / 195467894535064691365694668800000 * ρ ^ 19 ∧
    Y P 7 0 2 = 144312127924639157102301234031447 / 25979252330550862754611200000 * ρ ^ 18 ∧
    Y P 7 0 3 = 560812113829902722909984326163179 / 12561396731255362211020800000 * ρ ^ 17 ∧
    Y P 7 0 4 = 25896854735547451390257385165073 / 89564326069556949811200000 * ρ ^ 16 ∧
    Y P 7 0 5 = 9447298595571840492728420501 / 5712010591170723840000 * ρ ^ 15 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, low_q_genus7, swap_G7, projected_G_zero, projected_G_one,
    genus7_row_4, genus7_row_5, genus7_row_6, genus7_row_7, genus7_row_8, genus7_row_9,
    genus7_row_10, genus7_row_11, genus7_row_12, genus7_row_13, genus7_row_14, genus7_row_15,
    genus7_row_16, genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20, genus7_scale,
    genus7_bottom, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_1 :
    Y P 7 0 6 = 3213762127076984624980294429739 / 373184691956487290880000 * ρ ^ 14 ∧
    Y P 7 0 7 = 20032346378724824390988275759 / 484655444099334144000 * ρ ^ 13 ∧
    Y P 7 0 8 = 370165422251001791005249309 / 2014818550677504000 * ρ ^ 12 ∧
    Y P 7 0 9 = 414866278100156565331276031 / 548478383239987200 * ρ ^ 11 ∧
    Y P 7 0 10 = 85101415544345865271307219 / 29588244450508800 * ρ ^ 10 ∧
    Y P 7 0 11 = 4954321409943172200648209 / 493137407508480 * ρ ^ 9 ∧
    Y P 7 0 12 = 50067351370696592764117 / 1565515579392 * ρ ^ 8 ∧
    Y P 7 0 13 = 20954226596812974513347 / 228304355328 * ρ ^ 7 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus7, swap_G7, projected_G_zero, projected_G_one,
    genus7_row_8, genus7_row_9, genus7_row_10, genus7_row_11, genus7_row_12, genus7_row_13,
    genus7_row_14, genus7_row_15, genus7_row_16, genus7_row_17, genus7_row_18, genus7_row_19,
    genus7_row_20, genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_2 :
    Y P 7 0 14 = 318050736376706537569 / 1358954496 * ρ ^ 6 ∧
    Y P 7 0 15 = 209360861190671944105 / 402653184 * ρ ^ 5 ∧
    Y P 7 0 16 = 7097087176310748910865 / 7247757312 * ρ ^ 4 ∧
    Y P 7 0 17 = 151161325124719684775 / 100663296 * ρ ^ 3 ∧
    Y P 7 0 18 = 59018150737637466375 / 33554432 * ρ ^ 2 ∧
    Y P 7 0 19 = 46952154209405319875 / 33554432 * ρ ^ 1 ∧
    Y P 7 0 20 = 19034657111921075625 / 33554432 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus7, projected_G_zero, projected_G_one, genus7_row_16, genus7_row_17,
    genus7_row_18, genus7_row_19, genus7_row_20, genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_3 :
    Y P 7 1 1 = 9977845604230034902272471137162743 / 1828939364070780737924628480000 * ρ ^ 18 ∧
    Y P 7 1 2 = 8131757614802146982384624818129 / 184049768956122523238400000 * ρ ^ 17 ∧
    Y P 7 1 3 = 94019093783063729982976074260561 / 328402528921708815974400000 * ρ ^ 16 ∧
    Y P 7 1 4 = 2793523133194227448034308901017 / 1710429838133900083200000 * ρ ^ 15 ∧
    Y P 7 1 5 = 211176693782634816118848216943 / 24878979463765819392000 * ρ ^ 14 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, low_q_genus7, swap_G7, projected_G_one, genus7_row_4,
    genus7_row_5, genus7_row_6, genus7_row_7, genus7_row_8, genus7_row_9, genus7_row_10,
    genus7_row_11, genus7_row_12, genus7_row_13, genus7_row_14, genus7_row_15, genus7_row_16,
    genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20, genus7_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_4 :
    Y P 7 1 6 = 361370846511709483900804416383 / 8885349808487792640000 * ρ ^ 13 ∧
    Y P 7 1 7 = 21381114519755258546697730517 / 118471330779837235200 * ρ ^ 12 ∧
    Y P 7 1 8 = 109850528784212213710990352003 / 148089163474796544000 * ρ ^ 11 ∧
    Y P 7 1 9 = 305481361935758981384216971 / 108490229651865600 * ρ ^ 10 ∧
    Y P 7 1 10 = 177515231831100424121932721 / 18081704941977600 * ρ ^ 9 ∧
    Y P 7 1 11 = 1139351760748149415810961 / 36528696852480 * ρ ^ 8 ∧
    Y P 7 1 12 = 13595089251903482954731 / 152202903552 * ρ ^ 7 ∧
    Y P 7 1 13 = 121998006938626852457 / 536870912 * ρ ^ 6 ∧
    Y P 7 1 14 = 3649620174749475032057 / 7247757312 * ρ ^ 5 ∧
    Y P 7 1 15 = 2284586872995501362275 / 2415919104 * ρ ^ 4 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus7, swap_G7, projected_G_one, genus7_row_8, genus7_row_9,
    genus7_row_10, genus7_row_11, genus7_row_12, genus7_row_13, genus7_row_14, genus7_row_15,
    genus7_row_16, genus7_row_17, genus7_row_18, genus7_row_19, genus7_row_20, genus7_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus7_Y_5 :
    Y P 7 1 16 = 97012522993909668145 / 67108864 * ρ ^ 3 ∧
    Y P 7 1 17 = 113229682975187403625 / 67108864 * ρ ^ 2 ∧
    Y P 7 1 18 = 44861794116313799625 / 33554432 * ρ ^ 1 ∧
    Y P 7 1 19 = 18106137252802974375 / 33554432 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus7, projected_G_one, genus7_row_18, genus7_row_19, genus7_row_20, genus7_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Initial

/-! Genus 7. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus6_Y_0 :
    Y P 6 0 1 = 16743767457903956471925072707 / 1108358535110767253913600000 * ρ ^ 16 ∧
    Y P 6 0 2 = 5220385425746943746966937347 / 23090802814807651123200000 * ρ ^ 15 ∧
    Y P 6 0 3 = 253057776798418500592474031 / 139944259483682734080000 * ρ ^ 14 ∧
    Y P 6 0 4 = 57726093729055724801411281 / 4998009267274383360000 * ρ ^ 13 ∧
    Y P 6 0 5 = 1102948467190961348806973 / 17087211170168832000 * ρ ^ 12 ∧
    Y P 6 0 6 = 1001437265745907666812067 / 3085190905724928000 * ρ ^ 11 ∧
    Y P 6 0 7 = 14371866247019351628071 / 9686627647488000 * ρ ^ 10 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus6, swap_G6, projected_G_zero, projected_G_one,
    genus6_row_4, genus6_row_5, genus6_row_6, genus6_row_7, genus6_row_8, genus6_row_9,
    genus6_row_10, genus6_row_11, genus6_row_12, genus6_row_13, genus6_row_14, genus6_row_15,
    genus6_row_16, genus6_row_17, genus6_scale, genus6_bottom, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus6_Y_1 :
    Y P 6 0 8 = 558133120556417727193 / 90408524709888 * ρ ^ 9 ∧
    Y P 6 0 9 = 1595276392773132579019 / 68491306598400 * ρ ^ 8 ∧
    Y P 6 0 10 = 11275655968190581861 / 142690222080 * ρ ^ 7 ∧
    Y P 6 0 11 = 431251850703281633 / 1811939328 * ρ ^ 6 ∧
    Y P 6 0 12 = 282986665053959107 / 452984832 * ρ ^ 5 ∧
    Y P 6 0 13 = 1260670392883654285 / 905969664 * ρ ^ 4 ∧
    Y P 6 0 14 = 63623371892775695 / 25165824 * ρ ^ 3 ∧
    Y P 6 0 15 = 29492587207358275 / 8388608 * ρ ^ 2 ∧
    Y P 6 0 16 = 13963188456592375 / 4194304 * ρ ^ 1 ∧
    Y P 6 0 17 = 6756381511254375 / 4194304 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus6, swap_G6, projected_G_zero, projected_G_one, genus6_row_10, genus6_row_11,
    genus6_row_12, genus6_row_13, genus6_row_14, genus6_row_15, genus6_row_16, genus6_row_17,
    genus6_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus6_Y_2 :
    Y P 6 1 1 = 1703316823264422425792827337 / 7696934271602550374400000 * ρ ^ 15 ∧
    Y P 6 1 2 = 5554275142869018955333913 / 3109872432970727424000 * ρ ^ 14 ∧
    Y P 6 1 3 = 38026360587230779792065497 / 3332006178182922240000 * ρ ^ 13 ∧
    Y P 6 1 4 = 40221498348286017384053 / 632859672969216000 * ρ ^ 12 ∧
    Y P 6 1 5 = 655730068248045996010759 / 2056793937149952000 * ρ ^ 11 ∧
    Y P 6 1 6 = 32858013518794717894007 / 22602131177472000 * ρ ^ 10 ∧
    Y P 6 1 7 = 909253591610572924819 / 150680874516480 * ρ ^ 9 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus6, swap_G6, projected_G_one, genus6_row_4, genus6_row_5,
    genus6_row_6, genus6_row_7, genus6_row_8, genus6_row_9, genus6_row_10, genus6_row_11,
    genus6_row_12, genus6_row_13, genus6_row_14, genus6_row_15, genus6_row_16, genus6_row_17,
    genus6_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus6_Y_3 :
    Y P 6 1 8 = 172820495550076411333 / 7610145177600 * ρ ^ 8 ∧
    Y P 6 1 9 = 14618543204987095177 / 190253629440 * ρ ^ 7 ∧
    Y P 6 1 10 = 418086706143815911 / 1811939328 * ρ ^ 6 ∧
    Y P 6 1 11 = 182297929904194417 / 301989888 * ρ ^ 5 ∧
    Y P 6 1 12 = 404561483081042365 / 301989888 * ρ ^ 4 ∧
    Y P 6 1 13 = 20332172582666945 / 8388608 * ρ ^ 3 ∧
    Y P 6 1 14 = 28140011575050375 / 8388608 * ρ ^ 2 ∧
    Y P 6 1 15 = 13249527379213125 / 4194304 * ρ ^ 1 ∧
    Y P 6 1 16 = 6370302567754125 / 4194304 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus6, swap_G6, projected_G_one, genus6_row_10, genus6_row_11, genus6_row_12,
    genus6_row_13, genus6_row_14, genus6_row_15, genus6_row_16, genus6_row_17, genus6_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus6_Y_4 :
    Y P 6 2 2 = 22753141101515957688124091 / 1999203706909753344000 * ρ ^ 13 ∧
    Y P 6 2 3 = 1087108114608253585585471 / 17087211170168832000 * ρ ^ 12 ∧
    Y P 6 2 4 = 656220540224067632770909 / 2056793937149952000 * ρ ^ 11 ∧
    Y P 6 2 5 = 598036342307962500587 / 410947839590400 * ρ ^ 10 ∧
    Y P 6 2 6 = 13656111670074833687971 / 2260213117747200 * ρ ^ 9 ∧
    Y P 6 2 7 = 311545925717548760923 / 13698261319680 * ρ ^ 8 ∧
    Y P 6 2 8 = 131802135681714209893 / 1712282664960 * ρ ^ 7 ∧
    Y P 6 2 9 = 6284503241152130881 / 27179089920 * ρ ^ 6 ∧
    Y P 6 2 10 = 548247709562736539 / 905969664 * ρ ^ 5 ∧
    Y P 6 2 11 = 1217219983015417771 / 905969664 * ρ ^ 4 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus6, swap_G6, genus6_row_4, genus6_row_5, genus6_row_6, genus6_row_7,
    genus6_row_8, genus6_row_9, genus6_row_10, genus6_row_11, genus6_row_12, genus6_row_13,
    genus6_row_14, genus6_row_15, genus6_row_16, genus6_row_17, genus6_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

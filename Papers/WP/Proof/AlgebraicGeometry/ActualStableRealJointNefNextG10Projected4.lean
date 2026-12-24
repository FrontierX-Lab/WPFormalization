import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Projected3

/-! Genus 10. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_Y_18 :
    Y P 9 6 11 = 5040409118608181637867919094822659 / 157803970402713600 * ρ ^ 9 ∧
    Y P 9 6 12 = 3924368480509705244700237627865 / 50096498540544 * ρ ^ 8 ∧
    Y P 9 6 13 = 4335095331884146050788503174381 / 25048249270272 * ρ ^ 7 ∧
    Y P 9 6 14 = 2832019350576256111041504007417 / 8349416423424 * ρ ^ 6 ∧
    Y P 9 6 15 = 201019604507224071288845730605 / 347892350976 * ρ ^ 5 ∧
    Y P 9 6 16 = 2315742480669178124958504305195 / 2783138807808 * ρ ^ 4 ∧
    Y P 9 6 17 = 1174734281596486050160145425 / 1207959552 * ρ ^ 3 ∧
    Y P 9 6 18 = 348310587458598271544662625 / 402653184 * ρ ^ 2 ∧
    Y P 9 6 19 = 6707971086267819589409313125 / 12884901888 * ρ ^ 1 ∧
    Y P 9 6 20 = 682941385249049845108815625 / 4294967296 ∧
    Y P 9 7 7 = 2790395455404093467205063430542563 / 2164168736951500800 * ρ ^ 12 ∧
    Y P 9 7 8 = 5128925786937983646882552415432297 / 1262431763221708800 * ρ ^ 11 ∧
    Y P 9 7 9 = 14989750074218733520046999062470833 / 1262431763221708800 * ρ ^ 10 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus9, swap_G9, genus9_row_14, genus9_row_15, genus9_row_16,
    genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22,
    genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_19 :
    Y P 9 7 10 = 1344108878788777806351725688626059 / 42081058774056960 * ρ ^ 9 ∧
    Y P 9 7 11 = 52324900924217987386739230362671 / 667953313873920 * ρ ^ 8 ∧
    Y P 9 7 12 = 361257797189064137401417709045 / 2087354105856 * ρ ^ 7 ∧
    Y P 9 7 13 = 1888011628291023973174111522705 / 5566277615616 * ρ ^ 6 ∧
    Y P 9 7 14 = 536051689551781625913248242685 / 927712935936 * ρ ^ 5 ∧
    Y P 9 7 15 = 771912750051573518028643727725 / 927712935936 * ρ ^ 4 ∧
    Y P 9 7 16 = 25060922049196300925661178175 / 25769803776 * ρ ^ 3 ∧
    Y P 9 7 17 = 7430587506403226814609585625 / 8589934592 * ρ ^ 2 ∧
    Y P 9 7 18 = 2235969953944951893251708125 / 4294967296 * ρ ^ 1 ∧
    Y P 9 7 19 = 682930541684628444216384375 / 4294967296 ∧
    Y P 9 8 8 = 44969255246591185460296676668007657 / 3787295289665126400 * ρ ^ 10 ∧
    Y P 9 8 9 = 4032327358958770967538997794304297 / 126243176322170880 * ρ ^ 9 ∧
    Y P 9 8 10 = 156974734807061021031829627078319 / 2003859941621760 * ρ ^ 8 ∧
    Y P 9 8 11 = 8670190188182311180237232750935 / 50096498540544 * ρ ^ 7 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus9, swap_G9, genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19,
    genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25,
    genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_20 :
    Y P 9 8 12 = 5664037625129493232554942140845 / 16698832846848 * ρ ^ 6 ∧
    Y P 9 8 13 = 1608156208351295015207801411405 / 2783138807808 * ρ ^ 5 ∧
    Y P 9 8 14 = 2315740761529353596666098145275 / 2783138807808 * ρ ^ 4 ∧
    Y P 9 8 15 = 75182889791970156951614384525 / 77309411328 * ρ ^ 3 ∧
    Y P 9 8 16 = 22291821959425651212222267625 / 25769803776 * ρ ^ 2 ∧
    Y P 9 8 17 = 6707939168765724330815749375 / 12884901888 * ρ ^ 1 ∧
    Y P 9 8 18 = 682934712286328983021165625 / 4294967296 ∧
    Y P 9 9 9 = 1744163761334568656858190363157 / 22265110462464 * ρ ^ 8 ∧
    Y P 9 9 10 = 8670189764571692415549666627881 / 50096498540544 * ρ ^ 7 ∧
    Y P 9 9 11 = 354002355819674815551797629559 / 1043677052928 * ρ ^ 6 ∧
    Y P 9 9 12 = 1608156142488894740326277597905 / 2783138807808 * ρ ^ 5 ∧
    Y P 9 9 13 = 578935135956989734874031605525 / 695784701952 * ρ ^ 4 ∧
    Y P 9 9 14 = 18795719958655642471488994975 / 19327352832 * ρ ^ 3 ∧
    Y P 9 9 15 = 1393238434268656698278430875 / 1610612736 * ρ ^ 2 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus9, swap_G9, genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21,
    genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_21 :
    Y P 9 9 16 = 3353968809681519258373519375 / 6442450944 * ρ ^ 1 ∧
    Y P 9 9 17 = 341467835198765229075996875 / 2147483648 ∧
    Y P 9 10 10 = 472003109075441747768057954861 / 1391569403904 * ρ ^ 6 ∧
    Y P 9 10 11 = 33503254406243239489400419891 / 57982058496 * ρ ^ 5 ∧
    Y P 9 10 12 = 192978375088780540960116340925 / 231928233984 * ρ ^ 4 ∧
    Y P 9 10 13 = 12530478876721973598662005775 / 12884901888 * ρ ^ 3 ∧
    Y P 9 10 14 = 3715302001765190368870463125 / 4294967296 * ρ ^ 2 ∧
    Y P 9 10 15 = 1117988588209972977925301875 / 2147483648 * ρ ^ 1 ∧
    Y P 9 10 16 = 341466794963746484648240625 / 2147483648 ∧
    Y P 9 11 11 = 1157870399664221628479492427029 / 1391569403904 * ρ ^ 4 ∧
    Y P 9 11 12 = 12530480363211398725925312525 / 12884901888 * ρ ^ 3 ∧
    Y P 9 11 13 = 11145908432917353853871238125 / 12884901888 * ρ ^ 2 ∧
    Y P 9 11 14 = 3353969369151027873411790625 / 6442450944 * ρ ^ 1 ∧
    Y P 9 11 15 = 341467456931485685647721875 / 2147483648 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus9, swap_G9, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23,
    genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_22 :
    Y P 9 12 12 = 5572953445518193498179040625 / 6442450944 * ρ ^ 2 ∧
    Y P 9 12 13 = 13415868542984983733773740625 / 25769803776 * ρ ^ 1 ∧
    Y P 9 12 14 = 1365870073294620188122953125 / 8589934592 ∧
    Y P 9 13 13 = 1365867956323262899053421875 / 8589934592 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus9, swap_G9, genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

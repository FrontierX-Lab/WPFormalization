import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Projected0

/-! Genus 10. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_Y_5 :
    Y P 9 1 5 = 2263030911842107464779626508500447846916632111 /
      154795455728047793394306514944000000 * ρ ^ 20 ∧
    Y P 9 1 6 = 2667818665594453576842049924147132346112640153 /
      35992649671032091820704137216000000 * ρ ^ 19 ∧
    Y P 9 1 7 = 8947653052233296124435571864117435873754921 / 25257999769145327593476587520000 *
      ρ ^ 18 ∧
    Y P 9 1 8 = 8538093117400736894951204392342668071659631 / 5332244395708458047511724032000 *
      ρ ^ 17 ∧
    Y P 9 1 9 = 48069732344033287404406369912624098245388991 / 7016111046984813220410163200000 *
      ρ ^ 16 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, low_q_genus9, swap_G9, projected_G_one,
    genus9_row_7, genus9_row_8, genus9_row_9, genus9_row_10, genus9_row_11, genus9_row_12,
    genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18,
    genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24,
    genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_6 :
    Y P 9 1 10 = 115824383706651310625358262008943661032343 / 4176256575586198345482240000 * ρ ^
      15 ∧
    Y P 9 1 11 = 157841759929465234822319529163668009331 / 1488861524273154490368000 * ρ ^ 14 ∧
    Y P 9 1 12 = 56812229718504872231528080497909040217 / 148886152427315449036800 * ρ ^ 13 ∧
    Y P 9 1 13 = 78060008422744231490481693244291567 / 60596724634642022400 * ρ ^ 12 ∧
    Y P 9 1 14 = 20495154609216575011132863418672427 / 5049727052886835200 * ρ ^ 11 ∧
    Y P 9 1 15 = 11978589155673380384371726105540559 / 1009945410577367040 * ρ ^ 10 ∧
    Y P 9 1 16 = 5369922794705178925389723485919929 / 168324235096227840 * ρ ^ 9 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus9, swap_G9, projected_G_one, genus9_row_12, genus9_row_13,
    genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19,
    genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25,
    genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_7 :
    Y P 9 1 17 = 41804160299874968228081225472953 / 534362651099136 * ρ ^ 8 ∧
    Y P 9 1 18 = 11543310615570799918355184478841 / 66795331387392 * ρ ^ 7 ∧
    Y P 9 1 19 = 7539867708198962038210115204111 / 22265110462464 * ρ ^ 6 ∧
    Y P 9 1 20 = 2140398590177958203715192225655 / 3710851743744 * ρ ^ 5 ∧
    Y P 9 1 21 = 3081607365920928352158737391305 / 3710851743744 * ρ ^ 4 ∧
    Y P 9 1 22 = 100027290428898426210066575125 / 103079215104 * ρ ^ 3 ∧
    Y P 9 1 23 = 29651550336453740779322112875 / 34359738368 * ρ ^ 2 ∧
    Y P 9 1 24 = 8920368163519975971991056875 / 17179869184 * ρ ^ 1 ∧
    Y P 9 1 25 = 2723800520452144526208440625 / 17179869184 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus9, projected_G_one, genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22,
    genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_8 :
    Y P 9 2 2 = 2142290957942261958987748020849725192544806292463 /
      4669312044763124859063219439376793600000 * ρ ^ 22 ∧
    Y P 9 2 3 = 29427278983865246178724726386548842536508071989 /
      10899421206263129923116758728704000000 * ρ ^ 21 ∧
    Y P 9 2 4 = 903191742300253075354184609181150721748082615383 /
      61763386835491069564328299462656000000 * ρ ^ 20 ∧
    Y P 9 2 5 = 832644649940987720272543865400740733780581851 /
      11229706697362012648059690811392000 * ρ ^ 19 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, low_q_genus9, swap_G9, genus9_row_4,
    genus9_row_5, genus9_row_6, genus9_row_7, genus9_row_8, genus9_row_9, genus9_row_10,
    genus9_row_11, genus9_row_12, genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16,
    genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22,
    genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_9 :
    Y P 9 2 6 = 134268616311854421119967821497184110932904157 /
      378869996537179913902148812800000 * ρ ^ 18 ∧
    Y P 9 2 7 = 9856127416723297158644309300271283267825373 / 6152589687355913131744296960000 *
      ρ ^ 17 ∧
    Y P 9 2 8 = 1697444982651794546588526874712649001210799 / 247627448717111054838005760000 * ρ
      ^ 16 ∧
    Y P 9 2 9 = 347670588768995166209909786911979642471389 / 12528769726758595036446720000 * ρ ^
      15 ∧
    Y P 9 2 10 = 106368464509631179986073052469080369953 / 1002702659204369350656000 * ρ ^ 14 :=
      by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, low_q_genus9, swap_G9, genus9_row_8, genus9_row_9,
    genus9_row_10, genus9_row_11, genus9_row_12, genus9_row_13, genus9_row_14, genus9_row_15,
    genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21,
    genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

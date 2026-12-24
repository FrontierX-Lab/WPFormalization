import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Initial

/-! Genus 10. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_Y_0 :
    Y P 9 0 1 = 5159437039708828932785601936370384365870363104002213 /
      8847627969126927281023406496166812057600000000 * ρ ^ 25 ∧
    Y P 9 0 2 = 1360804656963875062649637959802141855259135877989097 /
      156488657957347013133747325782542254080000000 * ρ ^ 24 ∧
    Y P 9 0 3 = 188764608729869322556606782072311886855497515250969 /
      2684854425738796793961351177641656320000000 * ρ ^ 23 ∧
    Y P 9 0 4 = 27029088029820165351823060922321693772906213568057 /
      58366400559539060738290242992209920000000 * ρ ^ 22 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, inverse_9, low_q_genus9, swap_G9,
    projected_G_zero, projected_G_one, genus9_row_4, genus9_row_5, genus9_row_6, genus9_row_7,
    genus9_row_8, genus9_row_9, genus9_row_10, genus9_row_11, genus9_row_12, genus9_row_13,
    genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19,
    genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25,
    genus9_row_26, genus9_scale, genus9_bottom, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_1 :
    Y P 9 0 5 = 706552074401923768885007479349646663380169118507 /
      259406224709062492170178857743155200000 * ρ ^ 21 ∧
    Y P 9 0 6 = 70182428631153918094965778314621489948370741669 /
      4751029756576236120332946112512000000 * ρ ^ 20 ∧
    Y P 9 0 7 = 578248895867055704588346862751450163562601 / 7712710643792591104436600832000 * ρ
      ^ 19 ∧
    Y P 9 0 8 = 16986210770350163731244175424101495229538111 / 47358749567147489237768601600000
      * ρ ^ 18 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, low_q_genus9, swap_G9, projected_G_zero,
    projected_G_one, genus9_row_7, genus9_row_8, genus9_row_9, genus9_row_10, genus9_row_11,
    genus9_row_12, genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17,
    genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23,
    genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_2 :
    Y P 9 0 9 = 648950865980990646497040993837401277693255443 /
      399918329678134353563379302400000 * ρ ^ 17 ∧
    Y P 9 0 10 = 29255813908678528090325588148896605861652591 / 4209666628190887932246097920000
      * ρ ^ 16 ∧
    Y P 9 0 11 = 881971865465617100248746321169226579837 / 31321924316896487591116800 * ρ ^ 15 ∧
    Y P 9 0 12 = 240614654294242085742017573773320921827 / 2233292286409731735552000 * ρ ^ 14 ∧
    Y P 9 0 13 = 2667414792366345637158875099744805331 / 6871668573568405340160 * ρ ^ 13 ∧
    Y P 9 0 14 = 238475467477213436317604435193215233 / 181790173903926067200 * ρ ^ 12 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, low_q_genus9, swap_G9, projected_G_zero, projected_G_one,
    genus9_row_11, genus9_row_12, genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16,
    genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22,
    genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_3 :
    Y P 9 0 15 = 1253645552881769965774212441718837 / 302983623173210112 * ρ ^ 11 ∧
    Y P 9 0 16 = 4584767665554181635018698693977111 / 378729528966512640 * ρ ^ 10 ∧
    Y P 9 0 17 = 3292620434831832298024708443269941 / 100994541057736704 * ρ ^ 9 ∧
    Y P 9 0 18 = 128334521418650841238379034963341 / 1603087953297408 * ρ ^ 8 ∧
    Y P 9 0 19 = 17743851577885968100146294685543 / 100192997081088 * ρ ^ 7 ∧
    Y P 9 0 20 = 11607885226246485192451118541715 / 33397665693696 * ρ ^ 6 ∧
    Y P 9 0 21 = 6601458971016019902190971957385 / 11132555231232 * ρ ^ 5 ∧
    Y P 9 0 22 = 9521574525430998987269015277575 / 11132555231232 * ρ ^ 4 ∧
    Y P 9 0 23 = 77418257193521277930503732125 / 77309411328 * ρ ^ 3 ∧
    Y P 9 0 24 = 11499276319493166743241327625 / 12884901888 * ρ ^ 2 ∧
    Y P 9 0 25 = 27740039025938115037503216875 / 51539607552 * ρ ^ 1 ∧
    Y P 9 0 26 = 2830616227136542350765634375 / 17179869184 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus9, projected_G_zero, projected_G_one, genus9_row_17, genus9_row_18,
    genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24,
    genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_4 :
    Y P 9 1 1 = 15659219993319636496305722057445022971041323785581407 /
      1825701009502381819893718800796326297600000000 * ρ ^ 24 ∧
    Y P 9 1 2 = 62424874127414051091262766727074924351445931074947 /
      894951475246265597987117059213885440000000 * ρ ^ 23 ∧
    Y P 9 1 3 = 2555285217030052632719303295064938774595643987537 /
      5558704815194196260789546951639040000000 * ρ ^ 22 ∧
    Y P 9 1 4 = 343187932738232812758763550922906262347579591437 /
      127159914073069849103028851834880000000 * ρ ^ 21 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, inverse_9, low_q_genus9, swap_G9,
    projected_G_one, genus9_row_4, genus9_row_5, genus9_row_6, genus9_row_7, genus9_row_8,
    genus9_row_9, genus9_row_10, genus9_row_11, genus9_row_12, genus9_row_13, genus9_row_14,
    genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20,
    genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26,
    genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

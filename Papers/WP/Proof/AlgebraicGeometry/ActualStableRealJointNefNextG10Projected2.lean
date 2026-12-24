import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Projected1

/-! Genus 10. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_Y_10 :
    Y P 9 2 11 = 852774924066214366164260434523227904231 / 2233292286409731735552000 * ρ ^ 13 ∧
    Y P 9 2 12 = 609333280514883340189308993433795003 / 472654452150207774720 * ρ ^ 12 ∧
    Y P 9 2 13 = 12307421248300938469487915963774849 / 3029836231732101120 * ρ ^ 11 ∧
    Y P 9 2 14 = 35968918217209879280869662610468927 / 3029836231732101120 * ρ ^ 10 ∧
    Y P 9 2 15 = 3225216719149176619808276694743303 / 100994541057736704 * ρ ^ 9 ∧
    Y P 9 2 16 = 125551895173040154208632702339517 / 1603087953297408 * ρ ^ 8 ∧
    Y P 9 2 17 = 34672187133943455439033065487915 / 200385994162176 * ρ ^ 7 ∧
    Y P 9 2 18 = 22649900634203581000052363511895 / 66795331387392 * ρ ^ 6 ∧
    Y P 9 2 19 = 6430637264386711997353724276285 / 11132555231232 * ρ ^ 5 ∧
    Y P 9 2 20 = 9259741622066736834225386118925 / 11132555231232 * ρ ^ 4 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus9, swap_G9, genus9_row_13, genus9_row_14, genus9_row_15,
    genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20, genus9_row_21,
    genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26, genus9_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_11 :
    Y P 9 2 21 = 300613109135095834289223686675 / 309237645312 * ρ ^ 3 ∧
    Y P 9 2 22 = 89127183626080916643529076875 / 103079215104 * ρ ^ 2 ∧
    Y P 9 2 23 = 26817833504530129113553125625 / 51539607552 * ρ ^ 1 ∧
    Y P 9 2 24 = 2730083797315932633535334375 / 17179869184 ∧
    Y P 9 3 3 = 6642405380710539371300213249358574765269883663 /
      454142550260963746796531613696000000 * ρ ^ 20 ∧
    Y P 9 3 4 = 1788969923742166834041509162029866522260791517 /
      24126322982613699048565741977600000 * ρ ^ 19 ∧
    Y P 9 3 5 = 31171807753101696505438744740694609110166703 / 87951963481845337155855974400000
      * ρ ^ 18 ∧
    Y P 9 3 6 = 4576466690401055418794600848835061636644551 / 2856559497700959668309852160000 *
      ρ ^ 17 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, low_q_genus9, swap_G9, genus9_row_6,
    genus9_row_7, genus9_row_8, genus9_row_9, genus9_row_10, genus9_row_11, genus9_row_12,
    genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18,
    genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24,
    genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_12 :
    Y P 9 3 7 = 30314575272394281982178256359761217053697 / 4421918727091268836392960000 * ρ ^
      16 ∧
    Y P 9 3 8 = 1460967818286080390961392245733586467507 / 52641889608229390909440000 * ρ ^ 15 ∧
    Y P 9 3 9 = 23271094543994536546048248055138339807 / 219341206700955795456000 * ρ ^ 14 ∧
    Y P 9 3 10 = 167533520841105969649978133719271942557 / 438682413401911590912000 * ρ ^ 13 ∧
    Y P 9 3 11 = 95223703083770801354928140148111443 / 73852258148469964800 * ρ ^ 12 ∧
    Y P 9 3 12 = 80012703482021004964600016006670431 / 19693935506258657280 * ρ ^ 11 ∧
    Y P 9 3 13 = 899405129835877865414895012284249 / 75745905793302528 * ρ ^ 10 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus9, swap_G9, genus9_row_10, genus9_row_11, genus9_row_12,
    genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18,
    genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24,
    genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_13 :
    Y P 9 3 14 = 57606250368013822944918138157409 / 1803473947459584 * ρ ^ 9 ∧
    Y P 9 3 15 = 490562552574129964179841656263 / 6262062317568 * ρ ^ 8 ∧
    Y P 9 3 16 = 8670550255721056305929414308715 / 50096498540544 * ρ ^ 7 ∧
    Y P 9 3 17 = 708041201342568633159289607245 / 2087354105856 * ρ ^ 6 ∧
    Y P 9 3 18 = 1608259591430581099481924648965 / 2783138807808 * ρ ^ 5 ∧
    Y P 9 3 19 = 289490934464385594612404407675 / 347892350976 * ρ ^ 4 ∧
    Y P 9 3 20 = 18797636297915997587917026175 / 19327352832 * ρ ^ 3 ∧
    Y P 9 3 21 = 696709655253050113824774625 / 805306368 * ρ ^ 2 ∧
    Y P 9 3 22 = 3354526928940656736953310625 / 6442450944 * ρ ^ 1 ∧
    Y P 9 3 23 = 341540978095910691126153125 / 2147483648 ∧
    Y P 9 4 4 = 38098070747944435600887283387247658109836397 / 107496844255588745412712857600000
      * ρ ^ 18 ∧
    Y P 9 4 5 = 254245906734509312267122442044599476795143 / 158697749872275537128325120000 * ρ
      ^ 17 := by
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

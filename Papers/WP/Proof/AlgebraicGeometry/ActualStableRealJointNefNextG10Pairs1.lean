import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Pairs0

/-! Genus 10. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_omega_6 :
    normalized P 9 [1,10] 0 = 81764921297868174274480830695534878927 / 568662387743218728960000
      * ρ ^ 15 ∧
    normalized P 9 [1,11] 0 = 63642920488621859136642198966440897 / 132555335138279424000 * ρ ^
      14 ∧
    normalized P 9 [1,12] 0 = 26859758181633670440005998952199337 / 17674044685103923200 * ρ ^
      13 ∧
    normalized P 9 [1,13] 0 = 509103243855447164399651536575941 / 112216156730818560 * ρ ^ 12 ∧
    normalized P 9 [1,14] 0 = 118746214973879241597909881384971 / 9351346394234880 * ρ ^ 11 ∧
    normalized P 9 [1,15] 0 = 92103197160308725508807771411 / 2783138807808 * ρ ^ 10 ∧
    normalized P 9 [1,16] 0 = 1662406312069729223215017198949 / 20873541058560 * ρ ^ 9 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus9_Y_6, genus9_Y_7, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_7 :
    normalized P 9 [1,17] 0 = 325115350571220185760007342987 / 1855425871872 * ρ ^ 8 ∧
    normalized P 9 [1,18] 0 = 215294192001287529866849271455 / 618475290624 * ρ ^ 7 ∧
    normalized P 9 [1,19] 0 = 190084282102551774017674011275 / 309237645312 * ρ ^ 6 ∧
    normalized P 9 [1,20] 0 = 48709422118653043899479272945 / 51539607552 * ρ ^ 5 ∧
    normalized P 9 [1,21] 0 = 21132352615315237118306489005 / 17179869184 * ρ ^ 4 ∧
    normalized P 9 [1,22] 0 = 1396976414591844760246447875 / 1073741824 * ρ ^ 3 ∧
    normalized P 9 [1,23] 0 = 2251385296790531424878730375 / 2147483648 * ρ ^ 2 ∧
    normalized P 9 [1,24] 0 = 4914150835168678740363601875 / 8589934592 * ρ ^ 1 ∧
    normalized P 9 [1,25] 0 = 2723800520452144526208440625 / 17179869184 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus9_Y_7, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_8 :
    normalized P 9 [2,2] 0 = 569836297221663785094684041302200982131393179 /
      60047737201171873187541402255360000 * ρ ^ 22 ∧
    normalized P 9 [2,3] 0 = 2736168376186930527943700220300490247728993963 /
      65506622401278407113681529733120000 * ρ ^ 21 ∧
    normalized P 9 [2,4] 0 = 11885312249903515255326897672894527237476710511 /
      66719708001302081319490446950400000 * ρ ^ 20 ∧
    normalized P 9 [2,5] 0 = 5304277007943335729721361962711478324021337 /
      7220747619188536939338792960000 * ρ ^ 19 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, genus9_Y_8, genus9_Y_9, genus9_Y_10,
    genus9_Y_11, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_9 :
    normalized P 9 [2,6] 0 = 3075022575595634207965311158612790916985351 /
      1052416657047721983061524480000 * ρ ^ 18 ∧
    normalized P 9 [2,7] 0 = 113186788436778279847991327528134723531 /
      10124258365057450534502400 * ρ ^ 17 ∧
    normalized P 9 [2,8] 0 = 37326777348016656598694985747737616421 / 909859820389149966336000 *
      ρ ^ 16 ∧
    normalized P 9 [2,9] 0 = 19637580162419300593552092785739881213 / 136478973058372494950400 *
      ρ ^ 15 ∧
    normalized P 9 [2,10] 0 = 827992434265922010042420770598687983 / 1723219356797632512000 * ρ
      ^ 14 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, genus9_Y_9, genus9_Y_10, genus9_Y_11, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_10 :
    normalized P 9 [2,11] 0 = 16801203603275744481346226978884511 / 11046277928189952000 * ρ ^
      13 ∧
    normalized P 9 [2,12] 0 = 13758010891823814372382223664743603 / 3029836231732101120 * ρ ^ 12 ∧
    normalized P 9 [2,13] 0 = 23772023985554749978165618964399 / 1870269278846976 * ρ ^ 11 ∧
    normalized P 9 [2,14] 0 = 92198607322351862283979966975 / 2783138807808 * ρ ^ 10 ∧
    normalized P 9 [2,15] 0 = 998560869936440518494424351795 / 12524124635136 * ρ ^ 9 ∧
    normalized P 9 [2,16] 0 = 325509416683783305695145390835 / 1855425871872 * ρ ^ 8 ∧
    normalized P 9 [2,17] 0 = 8982370380852087550118237615 / 25769803776 * ρ ^ 7 ∧
    normalized P 9 [2,18] 0 = 285532355437721389959902488075 / 463856467968 * ρ ^ 6 ∧
    normalized P 9 [2,19] 0 = 48784661529453796366294099225 / 51539607552 * ρ ^ 5 ∧
    normalized P 9 [2,20] 0 = 2645972764192355815527535225 / 2147483648 * ρ ^ 4 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus9_Y_10, genus9_Y_11, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_11 :
    normalized P 9 [2,21] 0 = 8397110551460779580583876725 / 6442450944 * ρ ^ 3 ∧
    normalized P 9 [2,22] 0 = 2255828716691286901698909375 / 2147483648 * ρ ^ 2 ∧
    normalized P 9 [2,23] 0 = 307790805227563143198838125 / 536870912 * ρ ^ 1 ∧
    normalized P 9 [2,24] 0 = 2730083797315932633535334375 / 17179869184 ∧
    normalized P 9 [3,3] 0 = 229816512754635937020233704573267127501007773 /
      1289962131067064944952554291200000 * ρ ^ 20 ∧
    normalized P 9 [3,4] 0 = 389021912778948706333243600049082597792438469 /
      529521492073826042218178150400000 * ρ ^ 19 ∧
    normalized P 9 [3,5] 0 = 19989994919150434668742667334372192652033937 /
      6840708270810192889899909120000 * ρ ^ 18 ∧
    normalized P 9 [3,6] 0 = 10987176255768583700981274918276654785351 /
      982648606020281963642880000 * ρ ^ 17 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, genus9_Y_11, genus9_Y_12, genus9_Y_13, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

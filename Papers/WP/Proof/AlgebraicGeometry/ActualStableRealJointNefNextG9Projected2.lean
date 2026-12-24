import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Projected1

/-! Genus 9. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus8_Y_10 :
    Y P 8 3 7 = 18315257348768355429121985620387727 / 146227471133970530304000 * ρ ^ 13 ∧
    Y P 8 3 8 = 862325786191785890564388258729527 / 1805277421407043584000 * ρ ^ 12 ∧
    Y P 8 3 9 = 328351868179378164135444675184751 / 193422580865040384000 * ρ ^ 11 ∧
    Y P 8 3 10 = 16639874772693542748288217526917 / 2975732013308313600 * ρ ^ 10 ∧
    Y P 8 3 11 = 764316480323095593561123809387 / 45086848686489600 * ρ ^ 9 ∧
    Y P 8 3 12 = 9391869955716674844242285447 / 200385994162176 * ρ ^ 8 ∧
    Y P 8 3 13 = 975289817311042212852994963 / 8349416423424 * ρ ^ 7 ∧
    Y P 8 3 14 = 719392126049929420618558903 / 2783138807808 * ρ ^ 6 ∧
    Y P 8 3 15 = 230882787368050649082112645 / 463856467968 * ρ ^ 5 ∧
    Y P 8 3 16 = 376302102777933516037018165 / 463856467968 * ρ ^ 4 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus8, swap_G8, genus8_row_10, genus8_row_11, genus8_row_12,
    genus8_row_13, genus8_row_14, genus8_row_15, genus8_row_16, genus8_row_17, genus8_row_18,
    genus8_row_19, genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_11 :
    Y P 8 3 17 = 13847288887319396278044275 / 12884901888 * ρ ^ 3 ∧
    Y P 8 3 18 = 4660698902253633427062875 / 4294967296 * ρ ^ 2 ∧
    Y P 8 3 19 = 1594600853462034273480625 / 2147483648 * ρ ^ 1 ∧
    Y P 8 3 20 = 554688942898492064788125 / 2147483648 ∧
    Y P 8 4 4 = 346790932047780651040208254528550621 / 49079938388299339530240000 * ρ ^ 15 ∧
    Y P 8 4 5 = 14975310818885168533838661546899851 / 487424903779901767680000 * ρ ^ 14 ∧
    Y P 8 4 6 = 2153442165671032400954624840297 / 17193118299114700800 * ρ ^ 13 ∧
    Y P 8 4 7 = 862310029895167636004569212940273 / 1805277421407043584000 * ρ ^ 12 ∧
    Y P 8 4 8 = 766136942487890346072610806343093 / 451319355351760896000 * ρ ^ 11 ∧
    Y P 8 4 9 = 1848821263686779761843076939923 / 330636890367590400 * ρ ^ 10 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus8, swap_G8, genus8_row_8, genus8_row_9, genus8_row_10,
    genus8_row_11, genus8_row_12, genus8_row_13, genus8_row_14, genus8_row_15, genus8_row_16,
    genus8_row_17, genus8_row_18, genus8_row_19, genus8_row_20, genus8_row_21, genus8_row_22,
    genus8_row_23, genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_12 :
    Y P 8 4 10 = 311376652211656761744139087517 / 18368716131532800 * ρ ^ 9 ∧
    Y P 8 4 11 = 1043491839392579910885562553 / 22265110462464 * ρ ^ 8 ∧
    Y P 8 4 12 = 108358994212180361377737413 / 927712935936 * ρ ^ 7 ∧
    Y P 8 4 13 = 79926267465931485328595369 / 309237645312 * ρ ^ 6 ∧
    Y P 8 4 14 = 76953236731681815748555025 / 154618822656 * ρ ^ 5 ∧
    Y P 8 4 15 = 13935303464806584506365265 / 17179869184 * ρ ^ 4 ∧
    Y P 8 4 16 = 4614975992668449000567975 / 4294967296 * ρ ^ 3 ∧
    Y P 8 4 17 = 4659644857191079995364125 / 4294967296 * ρ ^ 2 ∧
    Y P 8 4 18 = 1594116713684209489149375 / 2147483648 * ρ ^ 1 ∧
    Y P 8 4 19 = 554461455533008129981875 / 2147483648 ∧
    Y P 8 5 5 = 555000518462192602970316576616819 / 4431135488908197888000 * ρ ^ 13 ∧
    Y P 8 5 6 = 18090516866227080281896791804247 / 37872952896651264000 * ρ ^ 12 ∧
    Y P 8 5 7 = 69649152474750807458995870118381 / 41029032304705536000 * ρ ^ 11 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus8, swap_G8, genus8_row_10, genus8_row_11, genus8_row_12,
    genus8_row_13, genus8_row_14, genus8_row_15, genus8_row_16, genus8_row_17, genus8_row_18,
    genus8_row_19, genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale,
    zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_13 :
    Y P 8 5 8 = 504227612514965769429479443793 / 90173697372979200 * ρ ^ 10 ∧
    Y P 8 5 9 = 254765065669375246554303287981 / 15028949562163200 * ρ ^ 9 ∧
    Y P 8 5 10 = 5217520526967758118388417063 / 111325552312320 * ρ ^ 8 ∧
    Y P 8 5 11 = 325081913091224025375924901 / 2783138807808 * ρ ^ 7 ∧
    Y P 8 5 12 = 239783478962078954629358401 / 927712935936 * ρ ^ 6 ∧
    Y P 8 5 13 = 76955183793913735896001955 / 154618822656 * ρ ^ 5 ∧
    Y P 8 5 14 = 125421880165599332736976555 / 154618822656 * ρ ^ 4 ∧
    Y P 8 5 15 = 4615176747951283701912725 / 4294967296 * ρ ^ 3 ∧
    Y P 8 5 16 = 4659913627205834524902375 / 4294967296 * ρ ^ 2 ∧
    Y P 8 5 17 = 1594237693451550009988125 / 2147483648 * ρ ^ 1 ∧
    Y P 8 5 18 = 554513952617350576475625 / 2147483648 ∧
    Y P 8 6 6 = 1785879000579573862189842416197 / 1052026469351424000 * ρ ^ 11 ∧
    Y P 8 6 7 = 33615169968591202698266271533 / 6011579824865280 * ρ ^ 10 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus8, swap_G8, genus8_row_12, genus8_row_13, genus8_row_14,
    genus8_row_15, genus8_row_16, genus8_row_17, genus8_row_18, genus8_row_19, genus8_row_20,
    genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

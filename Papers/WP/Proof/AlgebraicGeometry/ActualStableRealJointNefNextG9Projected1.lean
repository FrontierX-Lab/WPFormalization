import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Projected0

/-! Genus 9. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus8_Y_5 :
    Y P 8 1 5 = 8175961384754973572186845484903056627 / 26576178208275807653068800000 * ρ ^ 17 ∧
    Y P 8 1 6 = 26198302221648515717749185549887707597 / 17196350605354934363750400000 * ρ ^ 16 ∧
    Y P 8 1 7 = 409591082391127612438721690682190921 / 58003563549808310353920000 * ρ ^ 15 ∧
    Y P 8 1 8 = 314249213859704092695442048776483661 / 10235922979377937121280000 * ρ ^ 14 ∧
    Y P 8 1 9 = 4744338356798014984009810416972791 / 37910825849547915264000 * ρ ^ 13 ∧
    Y P 8 1 10 = 172298430367889338182117433757951 / 361055484281408716800 * ρ ^ 12 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, low_q_genus8, swap_G8, projected_G_one, genus8_row_7,
    genus8_row_8, genus8_row_9, genus8_row_10, genus8_row_11, genus8_row_12, genus8_row_13,
    genus8_row_14, genus8_row_15, genus8_row_16, genus8_row_17, genus8_row_18, genus8_row_19,
    genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_6 :
    Y P 8 1 11 = 5963544889298447643800530122829 / 3516774197546188800 * ρ ^ 11 ∧
    Y P 8 1 12 = 705073627935014782323938489323 / 126243176322170880 * ρ ^ 10 ∧
    Y P 8 1 13 = 39577126043127313495446717959 / 2337836598558720 * ρ ^ 9 ∧
    Y P 8 1 14 = 1041946419010404077564293099 / 22265110462464 * ρ ^ 8 ∧
    Y P 8 1 15 = 324540239684482907796444773 / 2783138807808 * ρ ^ 7 ∧
    Y P 8 1 16 = 8864345643986603992908731 / 34359738368 * ρ ^ 6 ∧
    Y P 8 1 17 = 230385510807769925220807425 / 463856467968 * ρ ^ 5 ∧
    Y P 8 1 18 = 13903348970499222282163115 / 17179869184 * ρ ^ 4 ∧
    Y P 8 1 19 = 4603154315525447435078325 / 4294967296 * ρ ^ 3 ∧
    Y P 8 1 20 = 4646305235002880386312375 / 4294967296 * ρ ^ 2 ∧
    Y P 8 1 21 = 1589016982634593777390125 / 2147483648 * ρ ^ 1 ∧
    Y P 8 1 22 = 552480922673509220015625 / 2147483648 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, low_q_genus8, swap_G8, projected_G_one, genus8_row_13, genus8_row_14,
    genus8_row_15, genus8_row_16, genus8_row_17, genus8_row_18, genus8_row_19, genus8_row_20,
    genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_7 :
    Y P 8 2 2 = 47378622172851454098266409725209452332609 / 4765693428664434379963603353600000 *
      ρ ^ 19 ∧
    Y P 8 2 3 = 43506361526194008706531031324372163339787 / 752477909789121217888990003200000 *
      ρ ^ 18 ∧
    Y P 8 2 4 = 989645255157640099092228854757416957021 / 3215717563201372726021324800000 * ρ ^
      17 ∧
    Y P 8 2 5 = 5242097665888753898166012058344243599 / 3439270121070986872750080000 * ρ ^ 16 ∧
    Y P 8 2 6 = 3688348744288864046825849464449491519 / 522032071948274793185280000 * ρ ^ 15 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, low_q_genus8, swap_G8, genus8_row_4, genus8_row_5,
    genus8_row_6, genus8_row_7, genus8_row_8, genus8_row_9, genus8_row_10, genus8_row_11,
    genus8_row_12, genus8_row_13, genus8_row_14, genus8_row_15, genus8_row_16, genus8_row_17,
    genus8_row_18, genus8_row_19, genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23,
    genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_8 :
    Y P 8 2 7 = 62889500466862555192409646630936071 / 2047184595875587424256000 * ρ ^ 14 ∧
    Y P 8 2 8 = 128188937486780638643109783884358611 / 1023592297937793712128000 * ρ ^ 13 ∧
    Y P 8 2 9 = 2586563065261838704862502485902207 / 5415832264221130752000 * ρ ^ 12 ∧
    Y P 8 2 10 = 18384346452507781402786139476871 / 10831664528442261504 * ρ ^ 11 ∧
    Y P 8 2 11 = 10586809929428811266715900204131 / 1893647644832563200 * ρ ^ 10 ∧
    Y P 8 2 12 = 213957951438361474426492269311 / 12624317632217088 * ρ ^ 9 ∧
    Y P 8 2 13 = 1043259342824443869135503405 / 22265110462464 * ρ ^ 8 ∧
    Y P 8 2 14 = 324996158256115641174322067 / 2783138807808 * ρ ^ 7 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus8, swap_G8, genus8_row_9, genus8_row_10, genus8_row_11,
    genus8_row_12, genus8_row_13, genus8_row_14, genus8_row_15, genus8_row_16, genus8_row_17,
    genus8_row_18, genus8_row_19, genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23,
    genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_9 :
    Y P 8 2 15 = 719136547220699886253164085 / 2783138807808 * ρ ^ 6 ∧
    Y P 8 2 16 = 230787860321111332063347215 / 463856467968 * ρ ^ 5 ∧
    Y P 8 2 17 = 376121515263726290625541975 / 463856467968 * ρ ^ 4 ∧
    Y P 8 2 18 = 4613148964646131154920675 / 4294967296 * ρ ^ 3 ∧
    Y P 8 2 19 = 4657539768186293940576625 / 4294967296 * ρ ^ 2 ∧
    Y P 8 2 20 = 1593283283781945687806875 / 2147483648 * ρ ^ 1 ∧
    Y P 8 2 21 = 554117903185134432519375 / 2147483648 ∧
    Y P 8 3 3 = 5237572794296032294992389241123477787 / 17014378641277104370483200000 * ρ ^ 17 ∧
    Y P 8 3 4 = 17653021870086816778329029127196339249 / 11581215713810466000076800000 * ρ ^ 16 ∧
    Y P 8 3 5 = 147548700647955398013907471271854997 / 20881282877930991727411200 * ρ ^ 15 ∧
    Y P 8 3 6 = 314485866286035877577118823548232553 / 10235922979377937121280000 * ρ ^ 14 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, low_q_genus8, swap_G8, genus8_row_6, genus8_row_7,
    genus8_row_8, genus8_row_9, genus8_row_10, genus8_row_11, genus8_row_12, genus8_row_13,
    genus8_row_14, genus8_row_15, genus8_row_16, genus8_row_17, genus8_row_18, genus8_row_19,
    genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

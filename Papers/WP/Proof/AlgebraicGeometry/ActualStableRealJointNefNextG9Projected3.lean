import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Projected2

/-! Genus 9. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus8_Y_14 :
    Y P 8 6 8 = 28307254813255277931798821407 / 1669883284684800 * ρ ^ 9 ∧
    Y P 8 6 9 = 15652577917211918132135439287 / 333976656936960 * ρ ^ 8 ∧
    Y P 8 6 10 = 12040084638372753087817417 / 103079215104 * ρ ^ 7 ∧
    Y P 8 6 11 = 79927945406981274122139697 / 309237645312 * ρ ^ 6 ∧
    Y P 8 6 12 = 25651772793448901666501935 / 51539607552 * ρ ^ 5 ∧
    Y P 8 6 13 = 41807388830496976992059755 / 51539607552 * ρ ^ 4 ∧
    Y P 8 6 14 = 4615192202428194113501775 / 4294967296 * ρ ^ 3 ∧
    Y P 8 6 15 = 4659938986029080451823125 / 4294967296 * ρ ^ 2 ∧
    Y P 8 6 16 = 1594256035676076763365375 / 2147483648 * ρ ^ 1 ∧
    Y P 8 6 17 = 554529559858641574081875 / 2147483648 ∧
    Y P 8 7 7 = 1132288961592790770196219349 / 66795331387392 * ρ ^ 9 ∧
    Y P 8 7 8 = 15652576453240864060120499693 / 333976656936960 * ρ ^ 8 ∧
    Y P 8 7 9 = 541803655825374419113416131 / 4638564679680 * ρ ^ 7 ∧
    Y P 8 7 10 = 79927888098061072043292395 / 309237645312 * ρ ^ 6 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus8, swap_G8, genus8_row_14, genus8_row_15, genus8_row_16, genus8_row_17,
    genus8_row_18, genus8_row_19, genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23,
    genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_15 :
    Y P 8 7 11 = 76955237069274325355524931 / 154618822656 * ρ ^ 5 ∧
    Y P 8 7 12 = 41807299772030245394366425 / 51539607552 * ρ ^ 4 ∧
    Y P 8 7 13 = 4615174155033647053573725 / 4294967296 * ρ ^ 3 ∧
    Y P 8 7 14 = 4659905122658867101395375 / 4294967296 * ρ ^ 2 ∧
    Y P 8 7 15 = 1594231477580559655963125 / 2147483648 * ρ ^ 1 ∧
    Y P 8 7 16 = 554512168932631605320625 / 2147483648 ∧
    Y P 8 8 8 = 4876235354085855076051732877 / 41747082117120 * ρ ^ 7 ∧
    Y P 8 8 9 = 1198919133746154087291798499 / 4638564679680 * ρ ^ 6 ∧
    Y P 8 8 10 = 76955297661883562935562549 / 154618822656 * ρ ^ 5 ∧
    Y P 8 8 11 = 125422113018927849601906429 / 154618822656 * ρ ^ 4 ∧
    Y P 8 8 12 = 13845557541951487083156425 / 12884901888 * ρ ^ 3 ∧
    Y P 8 8 13 = 4659926271992532172256625 / 4294967296 * ρ ^ 2 ∧
    Y P 8 8 14 = 1594246386517129296826875 / 2147483648 * ρ ^ 1 ∧
    Y P 8 8 15 = 554520073898999772939375 / 2147483648 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus8, swap_G8, genus8_row_16, genus8_row_17, genus8_row_18, genus8_row_19,
    genus8_row_20, genus8_row_21, genus8_row_22, genus8_row_23, genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus8_Y_16 :
    Y P 8 9 9 = 230865899422190745170118661 / 463856467968 * ρ ^ 5 ∧
    Y P 8 9 10 = 376266150037060345483289869 / 463856467968 * ρ ^ 4 ∧
    Y P 8 9 11 = 41536667717534776740738785 / 38654705664 * ρ ^ 3 ∧
    Y P 8 9 12 = 4659921465311832863017875 / 4294967296 * ρ ^ 2 ∧
    Y P 8 9 13 = 1594243114519555820945625 / 2147483648 * ρ ^ 1 ∧
    Y P 8 9 14 = 554521518892852018633125 / 2147483648 ∧
    Y P 8 10 10 = 4615182595445547347957735 / 4294967296 * ρ ^ 3 ∧
    Y P 8 10 11 = 13979771654363446147791575 / 12884901888 * ρ ^ 2 ∧
    Y P 8 10 12 = 1594241326270458980489375 / 2147483648 * ρ ^ 1 ∧
    Y P 8 10 13 = 554516785292301558601875 / 2147483648 ∧
    Y P 8 11 11 = 4782737969230781634449375 / 6442450944 * ρ ^ 1 ∧
    Y P 8 11 12 = 554520466981618583070625 / 2147483648 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    low_q_genus8, swap_G8, genus8_row_18, genus8_row_19, genus8_row_20, genus8_row_21,
    genus8_row_22, genus8_row_23, genus8_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

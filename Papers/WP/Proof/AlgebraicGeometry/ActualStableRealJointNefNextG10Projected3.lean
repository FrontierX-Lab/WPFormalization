import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Projected2

/-! Genus 10. Restore the projected two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_Y_14 :
    Y P 9 4 6 = 3368260107979319376946305561587140608953 / 491324303010140981821440000 * ρ ^ 16 ∧
    Y P 9 4 7 = 284074058726048468613056100394469006639 / 10235922979377937121280000 * ρ ^ 15 ∧
    Y P 9 4 8 = 1645409709246529036942248378443474827 / 15508974211178692608000 * ρ ^ 14 ∧
    Y P 9 4 9 = 814386116022253275567028387450800157 / 2132483954037070233600 * ρ ^ 13 ∧
    Y P 9 4 10 = 116382252523640834509308171833609833 / 90263871070352179200 * ρ ^ 12 ∧
    Y P 9 4 11 = 11112609488712838558040877510925733 / 2735268820313702400 * ρ ^ 11 ∧
    Y P 9 4 12 = 99930970488119076851216184255077 / 8416211754811392 * ρ ^ 10 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus9, swap_G9, genus9_row_10, genus9_row_11, genus9_row_12,
    genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18,
    genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24,
    genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_15 :
    Y P 9 4 13 = 44803247293575627986481741191603 / 1402701959135232 * ρ ^ 9 ∧
    Y P 9 4 14 = 1744145093547060539089066197851 / 22265110462464 * ρ ^ 8 ∧
    Y P 9 4 15 = 481670874902026230763156440745 / 2783138807808 * ρ ^ 7 ∧
    Y P 9 4 16 = 157331813848593833461823783555 / 463856467968 * ρ ^ 6 ∧
    Y P 9 4 17 = 11167525184969675367932733185 / 19327352832 * ρ ^ 5 ∧
    Y P 9 4 18 = 16081125523483134543011758175 / 19327352832 * ρ ^ 4 ∧
    Y P 9 4 19 = 4176694054920126126015403775 / 4294967296 * ρ ^ 3 ∧
    Y P 9 4 20 = 3715153474242400047813330375 / 4294967296 * ρ ^ 2 ∧
    Y P 9 4 21 = 1117932460430880811304713125 / 2147483648 * ρ ^ 1 ∧
    Y P 9 4 22 = 341445487566065887063434375 / 2147483648 ∧
    Y P 9 5 5 = 30314314943039452768639389397483254469723 / 4421918727091268836392960000 * ρ ^
      16 ∧
    Y P 9 5 6 = 58106211388223787933771672713195809973 / 2093711518509123502080000 * ρ ^ 15 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus9, swap_G9, genus9_row_10, genus9_row_11, genus9_row_12,
    genus9_row_13, genus9_row_14, genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18,
    genus9_row_19, genus9_row_20, genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24,
    genus9_row_25, genus9_row_26, genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_16 :
    Y P 9 5 7 = 59234891104845164375895645319742763181 / 558323071602432933888000 * ρ ^ 14 ∧
    Y P 9 5 8 = 21322180783661353120475866602108618293 / 55832307160243293388800 * ρ ^ 13 ∧
    Y P 9 5 9 = 1904444833265018110197503422950364403 / 1477045162969399296000 * ρ ^ 12 ∧
    Y P 9 5 10 = 100014001681515577684406646161712473 / 24617419382823321600 * ρ ^ 11 ∧
    Y P 9 5 11 = 3212087435854106139145197535629949 / 270521092118937600 * ρ ^ 10 ∧
    Y P 9 5 12 = 403232404348842544012117912807201 / 12624317632217088 * ρ ^ 9 ∧
    Y P 9 5 13 = 15697458837567283193217170626091 / 200385994162176 * ρ ^ 8 ∧
    Y P 9 5 14 = 4335090270976734700225448976575 / 25048249270272 * ρ ^ 7 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus9, swap_G9, genus9_row_12, genus9_row_13, genus9_row_14,
    genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20,
    genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26,
    genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

theorem genus9_Y_17 :
    Y P 9 5 15 = 2832015239684050752382360214795 / 8349416423424 * ρ ^ 6 ∧
    Y P 9 5 16 = 804076927288675049870766065545 / 1391569403904 * ρ ^ 5 ∧
    Y P 9 5 17 = 1157868348282382884321091592675 / 1391569403904 * ρ ^ 4 ∧
    Y P 9 5 18 = 37591362355216391128733551225 / 38654705664 * ρ ^ 3 ∧
    Y P 9 5 19 = 11145876800435157572113697375 / 12884901888 * ρ ^ 2 ∧
    Y P 9 5 20 = 3353953363962788923155194375 / 6442450944 * ρ ^ 1 ∧
    Y P 9 5 21 = 341464585672034847875978125 / 2147483648 ∧
    Y P 9 6 6 = 6509334608509026274643223500225099657 / 61354183692575047680000 * ρ ^ 14 ∧
    Y P 9 6 7 = 16401678129516144369591877820293288171 / 42947928584802533376000 * ρ ^ 13 ∧
    Y P 9 6 8 = 73247911252833065607230874714274541 / 56809429344976896000 * ρ ^ 12 ∧
    Y P 9 6 9 = 686909738209319019374645241572803 / 169075682574336000 * ρ ^ 11 ∧
    Y P 9 6 10 = 44969253412046074181065460296207051 / 3787295289665126400 * ρ ^ 10 := by
  simp (disch := decide) only [shifted_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, low_q_genus9, swap_G9, genus9_row_12, genus9_row_13, genus9_row_14,
    genus9_row_15, genus9_row_16, genus9_row_17, genus9_row_18, genus9_row_19, genus9_row_20,
    genus9_row_21, genus9_row_22, genus9_row_23, genus9_row_24, genus9_row_25, genus9_row_26,
    genus9_scale, zero_add]
  repeat' constructor
  all_goals push_cast
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

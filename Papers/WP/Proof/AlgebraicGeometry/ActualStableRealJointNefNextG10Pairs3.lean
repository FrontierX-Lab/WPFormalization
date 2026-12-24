import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Pairs2

/-! Genus 10. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_omega_17 :
    normalized P 9 [5,15] 0 = 991725733769950290303086675 / 1610612736 * ρ ^ 6 ∧
    normalized P 9 [5,16] 0 = 8133444856023458146811379975 / 8589934592 * ρ ^ 5 ∧
    normalized P 9 [5,17] 0 = 1323469179386283431071144575 / 1073741824 * ρ ^ 4 ∧
    normalized P 9 [5,18] 0 = 2800179485890699656670751825 / 2147483648 * ρ ^ 3 ∧
    normalized P 9 [5,19] 0 = 2256865974953994408315436125 / 2147483648 * ρ ^ 2 ∧
    normalized P 9 [5,20] 0 = 307951495802901980919264375 / 536870912 * ρ ^ 1 ∧
    normalized P 9 [5,21] 0 = 341464585672034847875978125 / 2147483648 ∧
    normalized P 9 [6,6] 0 = 4044515974483349404392044227710737 / 8416211754811392000 * ρ ^ 14 ∧
    normalized P 9 [6,7] 0 = 1493679060036597683366809606501061 / 981891371394662400 * ρ ^ 13 ∧
    normalized P 9 [6,8] 0 = 3822333130422307491101754083887693 / 841621175481139200 * ρ ^ 12 ∧
    normalized P 9 [6,9] 0 = 764245016728064193174236984349373 / 60115798248652800 * ρ ^ 11 ∧
    normalized P 9 [6,10] 0 = 27665272279121396583634435582403 / 834941642342400 * ρ ^ 10 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus9_Y_17, genus9_Y_18, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_18 :
    normalized P 9 [6,11] 0 = 37454447364385282623432838204979 / 469654673817600 * ρ ^ 9 ∧
    normalized P 9 [6,12] 0 = 23442446474509533923064638001119 / 133590662774784 * ρ ^ 8 ∧
    normalized P 9 [6,13] 0 = 23959465511407522689120112585 / 68719476736 * ρ ^ 7 ∧
    normalized P 9 [6,14] 0 = 31735279565846285025291256705 / 51539607552 * ρ ^ 6 ∧
    normalized P 9 [6,15] 0 = 32533852700001591966818906115 / 34359738368 * ρ ^ 5 ∧
    normalized P 9 [6,16] 0 = 21175570524622390071696786285 / 17179869184 * ρ ^ 4 ∧
    normalized P 9 [6,17] 0 = 2800191345560849298131148075 / 2147483648 * ρ ^ 3 ∧
    normalized P 9 [6,18] 0 = 9027521433770575233171799125 / 8589934592 * ρ ^ 2 ∧
    normalized P 9 [6,19] 0 = 1231818745252811572419688125 / 2147483648 * ρ ^ 1 ∧
    normalized P 9 [6,20] 0 = 682941385249049845108815625 / 4294967296 ∧
    normalized P 9 [7,7] 0 = 1274110782840380414304526666184267 / 280540391827046400 * ρ ^ 12 ∧
    normalized P 9 [7,8] 0 = 59441270961961098067535412192497 / 4675673197117440 * ρ ^ 11 ∧
    normalized P 9 [7,9] 0 = 2766526670357155045903013222629 / 83494164234240 * ρ ^ 10 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus9_Y_18, genus9_Y_19, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_19 :
    normalized P 9 [7,10] 0 = 499392479702164283433984093451 / 6262062317568 * ρ ^ 9 ∧
    normalized P 9 [7,11] 0 = 2441920425657073111498747642357 / 13915694039040 * ρ ^ 8 ∧
    normalized P 9 [7,12] 0 = 215635044463837821724158916945 / 618475290624 * ρ ^ 7 ∧
    normalized P 9 [7,13] 0 = 21156831555822173939545685725 / 34359738368 * ρ ^ 6 ∧
    normalized P 9 [7,14] 0 = 16266901234541644412629428525 / 17179869184 * ρ ^ 5 ∧
    normalized P 9 [7,15] 0 = 21175520079046577672233730925 / 17179869184 * ρ ^ 4 ∧
    normalized P 9 [7,16] 0 = 1400090468258727863526984075 / 1073741824 * ρ ^ 3 ∧
    normalized P 9 [7,17] 0 = 2256866945546034236469429375 / 2147483648 * ρ ^ 2 ∧
    normalized P 9 [7,18] 0 = 1231806733919914020661918125 / 2147483648 * ρ ^ 1 ∧
    normalized P 9 [7,19] 0 = 682930541684628444216384375 / 4294967296 ∧
    normalized P 9 [8,8] 0 = 25615992709737241201614302221 / 773094113280 * ρ ^ 10 ∧
    normalized P 9 [8,9] 0 = 3745444573725913556299818583567 / 46965467381760 * ρ ^ 9 ∧
    normalized P 9 [8,10] 0 = 2441921264917540881009767470381 / 13915694039040 * ρ ^ 8 ∧
    normalized P 9 [8,11] 0 = 13477196836208345643999131965 / 38654705664 * ρ ^ 7 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus9_Y_19, genus9_Y_20, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_20 :
    normalized P 9 [8,12] 0 = 285617414538728279883453438575 / 463856467968 * ρ ^ 6 ∧
    normalized P 9 [8,13] 0 = 16266916366843038808655869125 / 17179869184 * ρ ^ 5 ∧
    normalized P 9 [8,14] 0 = 2646943564908050073741450375 / 2147483648 * ρ ^ 4 ∧
    normalized P 9 [8,15] 0 = 2800186436308718663462030775 / 2147483648 * ρ ^ 3 ∧
    normalized P 9 [8,16] 0 = 2256873689250257302070220375 / 2147483648 * ρ ^ 2 ∧
    normalized P 9 [8,17] 0 = 307953078377168888076538125 / 536870912 * ρ ^ 1 ∧
    normalized P 9 [8,18] 0 = 682934712286328983021165625 / 4294967296 ∧
    normalized P 9 [9,9] 0 = 87909164821803118937650281018101 / 500964985405440 * ρ ^ 8 ∧
    normalized P 9 [9,10] 0 = 161726357001063818459220127975 / 463856467968 * ρ ^ 7 ∧
    normalized P 9 [9,11] 0 = 107106528194414854727826151519 / 173946175488 * ρ ^ 6 ∧
    normalized P 9 [9,12] 0 = 97601491555489786449181872275 / 103079215104 * ρ ^ 5 ∧
    normalized P 9 [9,13] 0 = 21175546053298961541473631375 / 17179869184 * ρ ^ 4 ∧
    normalized P 9 [9,14] 0 = 2800185952734874450438216525 / 2147483648 * ρ ^ 3 ∧
    normalized P 9 [9,15] 0 = 4513746112343230066237308375 / 4294967296 * ρ ^ 2 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus9_Y_20, genus9_Y_21, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_21 :
    normalized P 9 [9,16] 0 = 615906107480047414574919375 / 1073741824 * ρ ^ 1 ∧
    normalized P 9 [9,17] 0 = 341467835198765229075996875 / 2147483648 ∧
    normalized P 9 [10,10] 0 = 142808700060051069137527673239 / 231928233984 * ρ ^ 6 ∧
    normalized P 9 [10,11] 0 = 36600559691704575447482931329 / 38654705664 * ρ ^ 5 ∧
    normalized P 9 [10,12] 0 = 63526634966625233514498111725 / 51539607552 * ρ ^ 4 ∧
    normalized P 9 [10,13] 0 = 1400092796252433549881439825 / 1073741824 * ρ ^ 3 ∧
    normalized P 9 [10,14] 0 = 2256872392116433125882973125 / 2147483648 * ρ ^ 2 ∧
    normalized P 9 [10,15] 0 = 615905426598944236404024375 / 1073741824 * ρ ^ 1 ∧
    normalized P 9 [10,16] 0 = 341466794963746484648240625 / 2147483648 ∧
    normalized P 9 [11,11] 0 = 1985207617300420902448270211 / 1610612736 * ρ ^ 4 ∧
    normalized P 9 [11,12] 0 = 25201674714862805597024812225 / 19327352832 * ρ ^ 3 ∧
    normalized P 9 [11,13] 0 = 2256873248708788737130228125 / 2147483648 * ρ ^ 2 ∧
    normalized P 9 [11,14] 0 = 307953068840209463254959375 / 536870912 * ρ ^ 1 ∧
    normalized P 9 [11,15] 0 = 341467456931485685647721875 / 2147483648 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus9_Y_21, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

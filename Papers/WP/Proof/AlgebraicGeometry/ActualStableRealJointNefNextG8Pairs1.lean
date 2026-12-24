import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG8Pairs0

/-! Genus 8. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus7_omega_7 :
    normalized P 7 [2,9] 0 = 129188268102336011302927 / 3852635996160 * ρ ^ 9 ∧
    normalized P 7 [2,10] 0 = 29838995238319141263551 / 326149079040 * ρ ^ 8 ∧
    normalized P 7 [2,11] 0 = 341809007671013843821 / 1509949440 * ρ ^ 7 ∧
    normalized P 7 [2,12] 0 = 5436166299520134561215 / 10871635968 * ρ ^ 6 ∧
    normalized P 7 [2,13] 0 = 129646358252403804275 / 134217728 * ρ ^ 5 ∧
    normalized P 7 [2,14] 0 = 6654343799860207425 / 4194304 * ρ ^ 4 ∧
    normalized P 7 [2,15] 0 = 35683565131078589725 / 16777216 * ρ ^ 3 ∧
    normalized P 7 [2,16] 0 = 36604867152424395825 / 16777216 * ρ ^ 2 ∧
    normalized P 7 [2,17] 0 = 6384780528135384375 / 4194304 * ρ ^ 1 ∧
    normalized P 7 [2,18] 0 = 18177561857350520625 / 33554432 ∧
    normalized P 7 [3,3] 0 = 21769481992202301057262028671 / 296178326949593088000 * ρ ^ 14 ∧
    normalized P 7 [3,4] 0 = 2089375835962528402556201 / 7397061112627200 * ρ ^ 13 ∧
    normalized P 7 [3,5] 0 = 238995049562520764590239773 / 232479063539712000 * ρ ^ 12 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, genus7_Y_7, genus7_Y_8, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_8 :
    normalized P 7 [3,6] 0 = 18199340483669223226600031 / 5166201411993600 * ρ ^ 11 ∧
    normalized P 7 [3,7] 0 = 463866296040671174510093 / 41094783959040 * ρ ^ 10 ∧
    normalized P 7 [3,8] 0 = 172303320329470002235771 / 5136847994880 * ρ ^ 9 ∧
    normalized P 7 [3,9] 0 = 71638064843664161929229 / 782757789696 * ρ ^ 8 ∧
    normalized P 7 [3,10] 0 = 12309888871004644048597 / 54358179840 * ρ ^ 7 ∧
    normalized P 7 [3,11] 0 = 339910569996098703875 / 679477248 * ρ ^ 6 ∧
    normalized P 7 [3,12] 0 = 259424732137684502025 / 268435456 * ρ ^ 5 ∧
    normalized P 7 [3,13] 0 = 213065337893756168275 / 134217728 * ρ ^ 4 ∧
    normalized P 7 [3,14] 0 = 35708593937267676425 / 16777216 * ρ ^ 3 ∧
    normalized P 7 [3,15] 0 = 73271579638986503775 / 33554432 * ρ ^ 2 ∧
    normalized P 7 [3,16] 0 = 12782880779821527375 / 8388608 * ρ ^ 1 ∧
    normalized P 7 [3,17] 0 = 9100845895659643125 / 16777216 ∧
    normalized P 7 [4,4] 0 = 185877563370418507869952819 / 180817049419776000 * ρ ^ 12 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus7_Y_8, genus7_Y_9, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_9 :
    normalized P 7 [4,5] 0 = 10615868732147406655526297 / 3013617490329600 * ρ ^ 11 ∧
    normalized P 7 [4,6] 0 = 220878435453334706420191 / 19568944742400 * ρ ^ 10 ∧
    normalized P 7 [4,7] 0 = 38287405011746540660569 / 1141521776640 * ρ ^ 9 ∧
    normalized P 7 [4,8] 0 = 663267814129311997021 / 7247757312 * ρ ^ 8 ∧
    normalized P 7 [4,9] 0 = 4102925580881519335879 / 18119393280 * ρ ^ 7 ∧
    normalized P 7 [4,10] 0 = 302108056694163565937 / 603979776 * ρ ^ 6 ∧
    normalized P 7 [4,11] 0 = 97269949452454385243 / 100663296 * ρ ^ 5 ∧
    normalized P 7 [4,12] 0 = 639073626478482074425 / 402653184 * ρ ^ 4 ∧
    normalized P 7 [4,13] 0 = 17849793700084621275 / 8388608 * ρ ^ 3 ∧
    normalized P 7 [4,14] 0 = 36623413498522175325 / 16777216 * ρ ^ 2 ∧
    normalized P 7 [4,15] 0 = 12776984301411705375 / 8388608 * ρ ^ 1 ∧
    normalized P 7 [4,16] 0 = 9095054711507139375 / 16777216 ∧
    normalized P 7 [5,5] 0 = 64423678258096092451087 / 5707608883200 * ρ ^ 10 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus7_Y_9, genus7_Y_10, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_10 :
    normalized P 7 [5,6] 0 = 41022911083118676298873 / 1223059046400 * ρ ^ 9 ∧
    normalized P 7 [5,7] 0 = 3316406184998319408281 / 36238786560 * ρ ^ 8 ∧
    normalized P 7 [5,8] 0 = 113973160172511014089 / 503316480 * ρ ^ 7 ∧
    normalized P 7 [5,9] 0 = 226588626205982389921 / 452984832 * ρ ^ 6 ∧
    normalized P 7 [5,10] 0 = 97274151196104197315 / 100663296 * ρ ^ 5 ∧
    normalized P 7 [5,11] 0 = 3328697269005393285 / 2097152 * ρ ^ 4 ∧
    normalized P 7 [5,12] 0 = 107106797242893422975 / 50331648 * ρ ^ 3 ∧
    normalized P 7 [5,13] 0 = 36627119762680772325 / 16777216 * ρ ^ 2 ∧
    normalized P 7 [5,14] 0 = 6389365923212146875 / 4194304 * ρ ^ 1 ∧
    normalized P 7 [5,15] 0 = 9096634125366913125 / 16777216 ∧
    normalized P 7 [6,6] 0 = 79593876167157191921081 / 869730877440 * ρ ^ 8 ∧
    normalized P 7 [6,7] 0 = 547071438772435802225 / 2415919104 * ρ ^ 7 ∧
    normalized P 7 [6,8] 0 = 302118660814073176931 / 603979776 * ρ ^ 6 ∧
    normalized P 7 [6,9] 0 = 389097183281205881911 / 402653184 * ρ ^ 5 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus7_Y_10, genus7_Y_11, zero_add]
  repeat' constructor
  all_goals ring

theorem genus7_omega_11 :
    normalized P 7 [6,10] 0 = 319555458062038939741 / 201326592 * ρ ^ 4 ∧
    normalized P 7 [6,11] 0 = 53553545088947010107 / 25165824 * ρ ^ 3 ∧
    normalized P 7 [6,12] 0 = 146509117863213029925 / 67108864 * ρ ^ 2 ∧
    normalized P 7 [6,13] 0 = 25557801887696203125 / 16777216 * ρ ^ 1 ∧
    normalized P 7 [6,14] 0 = 18194108906497899375 / 33554432 ∧
    normalized P 7 [7,7] 0 = 201411947532415824919 / 402653184 * ρ ^ 6 ∧
    normalized P 7 [7,8] 0 = 64849420092613158145 / 67108864 * ρ ^ 5 ∧
    normalized P 7 [7,9] 0 = 319554230684429031005 / 201326592 * ρ ^ 4 ∧
    normalized P 7 [7,10] 0 = 8925525554723752975 / 4194304 * ρ ^ 3 ∧
    normalized P 7 [7,11] 0 = 18313404706807955745 / 8388608 * ρ ^ 2 ∧
    normalized P 7 [7,12] 0 = 25557020281826158125 / 16777216 * ρ ^ 1 ∧
    normalized P 7 [7,13] 0 = 18192852754206755625 / 33554432 ∧
    normalized P 7 [8,8] 0 = 3328703153849032245 / 2097152 * ρ ^ 4 ∧
    normalized P 7 [8,9] 0 = 53553445339855676215 / 25165824 * ρ ^ 3 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    genus7_Y_11, genus7_Y_12, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

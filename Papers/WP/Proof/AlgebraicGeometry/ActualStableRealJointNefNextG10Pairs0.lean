import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Projected4

/-! Genus 10. Recover the two-point coefficients. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus9_omega_0 :
    normalized P 9 [0,1] 0 = 6743656622052669068362670455590086293465297020193247 /
      70999483702870404106977953364301578240000000 * ρ ^ 25 ∧
    normalized P 9 [0,2] 0 = 1844134159673947106012196459855928203684328928892173 /
      4057113354449737377541597335102947328000000 * ρ ^ 24 ∧
    normalized P 9 [0,3] 0 = 1277199332955589195495950702922886015810044638749 /
      602660926091761345445870073544704000000 * ρ ^ 23 ∧
    normalized P 9 [0,4] 0 = 2263109866871164881148071936675850399976988803 /
      235481322357536757598201577472000000 * ρ ^ 22 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, inverse_9, genus9_Y_0, genus9_Y_1, genus9_Y_2,
    genus9_Y_3, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_1 :
    normalized P 9 [0,5] 0 = 184807386696695821818206149910123160039238043 /
      4367108160085227140912101982208000 * ρ ^ 21 ∧
    normalized P 9 [0,6] 0 = 202199351827737022433135407839558923343323753 /
      1119771323098776189977462046720000 * ρ ^ 20 ∧
    normalized P 9 [0,7] 0 = 3310567189403089790283287884059461668067123 /
      4443536996423715039593103360000 * ρ ^ 19 ∧
    normalized P 9 [0,8] 0 = 240041181220785435210685803531769715530531 /
      80955127465209383312424960000 * ρ ^ 18 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, genus9_Y_1, genus9_Y_2, genus9_Y_3, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_2 :
    normalized P 9 [0,9] 0 = 81273908130458194940879671516459185226133 /
      7159296986719197163683840000 * ρ ^ 17 ∧
    normalized P 9 [0,10] 0 = 568911706336639805859039507818944621339 /
      13647897305837249495040000 * ρ ^ 16 ∧
    normalized P 9 [0,11] 0 = 7679828153914061363259887633942161279 / 52491912714758651904000 *
      ρ ^ 15 ∧
    normalized P 9 [0,12] 0 = 103696503328729001376292430661253873 / 212088536221247078400 * ρ ^
      14 ∧
    normalized P 9 [0,13] 0 = 608352680796202019587281390278473 / 392756548557864960 * ρ ^ 13 ∧
    normalized P 9 [0,14] 0 = 1558085526903490853529694933339307 / 336648470192455680 * ρ ^ 12
      := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, genus9_Y_2, genus9_Y_3, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_3 :
    normalized P 9 [0,15] 0 = 727549307009522691194168331387301 / 56108078365409280 * ρ ^ 11 ∧
    normalized P 9 [0,16] 0 = 3766039448321482410851967001027 / 111325552312320 * ρ ^ 10 ∧
    normalized P 9 [0,17] 0 = 63798699471744812515563755825 / 782757789696 * ρ ^ 9 ∧
    normalized P 9 [0,18] 0 = 23985250177969950591980625661745 / 133590662774784 * ρ ^ 8 ∧
    normalized P 9 [0,19] 0 = 220891391242607103141397374815 / 618475290624 * ρ ^ 7 ∧
    normalized P 9 [0,20] 0 = 292955355283351359758766823645 / 463856467968 * ρ ^ 6 ∧
    normalized P 9 [0,21] 0 = 33415884183824758438504596915 / 34359738368 * ρ ^ 5 ∧
    normalized P 9 [0,22] 0 = 21782166497988217391955209325 / 17179869184 * ρ ^ 4 ∧
    normalized P 9 [0,23] 0 = 2885057615407764368045348875 / 2147483648 * ρ ^ 3 ∧
    normalized P 9 [0,24] 0 = 37269508048633710133763353875 / 34359738368 * ρ ^ 2 ∧
    normalized P 9 [0,25] 0 = 5095109208845776231378141875 / 8589934592 * ρ ^ 1 ∧
    normalized P 9 [0,26] 0 = 2830616227136542350765634375 / 17179869184 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, genus9_Y_3, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_4 :
    normalized P 9 [1,1] 0 = 3035463412545794610654835345303740527435619125623549 /
      6761855590749562295902662225171578880000000 * ρ ^ 24 ∧
    normalized P 9 [1,2] 0 = 1387306508595279413229988995304279269535012397419 /
      662927018700937479990457080899174400000 * ρ ^ 23 ∧
    normalized P 9 [1,3] 0 = 4557065818291239154762127468752924781214215489 /
      480381897609374985500331218042880000 * ρ ^ 22 ∧
    normalized P 9 [1,4] 0 = 20891228594152915533091944973322112663395341031 /
      500397810009765609896178352128000000 * ρ ^ 21 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, inverse_9, genus9_Y_4, genus9_Y_5, genus9_Y_6,
    genus9_Y_7, zero_add]
  repeat' constructor
  all_goals ring

theorem genus9_omega_5 :
    normalized P 9 [1,5] 0 = 19635252834242929893428901577585601944802831 /
      110280509093061291437174292480000 * ρ ^ 20 ∧
    normalized P 9 [1,6] 0 = 16312041239804559782013227175467426178991631 /
      22217684982118575197965516800000 * ρ ^ 19 ∧
    normalized P 9 [1,7] 0 = 60259713823501427747068964926699997349773 /
      20635620726425921236500480000 * ρ ^ 18 ∧
    normalized P 9 [1,8] 0 = 31107097537089229546821810667284970093889 /
      2784171050390798896988160000 * ρ ^ 17 ∧
    normalized P 9 [1,9] 0 = 68865220028405767270604245133690263 / 1679741206872276860928 * ρ ^
      16 := by
  simp (disch := decide) only [two_point_from_Y, recoverAt, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4,
    inverse_5, inverse_6, inverse_7, inverse_8, genus9_Y_5, genus9_Y_6, genus9_Y_7, zero_add]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG10Jets

/-! Genus 10. Evaluate the one-point denominators by genus splitting. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

set_option maxHeartbeats 600000 in
-- The finite splitting sum has a cubic number of terms in this row.
theorem genus10_scale :
    Progression.W P 10 3 = (4378780605775 * 10 ^ 43 +
      9649434596564132359029868653103751554687827) /
      460076654394600218613217137800674226995200000000 * ρ ^ 25 ∧
    Progression.W P 10 4 = (20854986510638 * 10 ^ 43 +
      8908348210691650196713726163588701144283421) /
      306717769596400145742144758533782817996800000000 * ρ ^ 24 ∧
    Progression.W P 10 5 = (27169375862 * 10 ^ 43 + 3283245596753268324478237673536129730916113)
      / 64436506217731123055072428263399751680000000 * ρ ^ 23 ∧
    Progression.W P 10 6 = 3428362494103213603800554996091923559178055410574899 /
      143671139838865380278868290442362880000000 * ρ ^ 22 ∧
    Progression.W P 10 7 = 1489095737368521864611665635900573279490150156397 /
      11824785171923076566161999213363200000 * ρ ^ 21 ∧
    Progression.W P 10 8 = 499850795652664074386138252605322945933766171695897 /
      798172999104807668215934946902016000000 * ρ ^ 20 ∧
    Progression.W P 10 9 = 9344285547013428274182616164619868172551538515509 /
      3167353171050824080221964075008000000 * ρ ^ 19 ∧
    Progression.W P 10 10 = 1045020326728847922353620562921071872307829316451 /
      79183829276270602005549101875200000 * ρ ^ 18 ∧
    Progression.W P 10 11 = 134598328775282430601125732105951199199247045391 /
      2399509978068806121380275814400000 * ρ ^ 17 ∧
    Progression.W P 10 12 = 167560251338985667990503132779704316732276243 /
      740161165396200075999313920000 * ρ ^ 16 ∧
    Progression.W P 10 13 = 13354658441780022468770078189505602612809043 /
      15420024279087501583319040000 * ρ ^ 15 ∧
    Progression.W P 10 14 = 2841587548152309258129332226382166612449699 /
      907060251711029504901120000 * ρ ^ 14 ∧
    Progression.W P 10 15 = 322868243147604219762475948610298693163117 /
      30235341723700983496704000 * ρ ^ 13 ∧
    Progression.W P 10 16 = 41393873595176106539875346557070388317 / 1211934492692840448000 * ρ
      ^ 12 ∧
    Progression.W P 10 17 = 18537894644211946606019088765346364711 / 181790173903926067200 * ρ ^
      11 ∧
    Progression.W P 10 18 = 814820245819843988778297358729460027 / 2885558315935334400 * ρ ^ 10 ∧
    Progression.W P 10 19 = 7267460537233790074305321661530916967 / 10099454105773670400 * ρ ^ 9 ∧
    Progression.W P 10 20 = 643019897538918885529066574421153277 / 384741108791377920 * ρ ^ 8 ∧
    Progression.W P 10 21 = 56034039143432092494439918500213229 / 16030879532974080 * ρ ^ 7 ∧
    Progression.W P 10 22 = 6927068860103570378596137984182369 / 1068725302198272 * ρ ^ 6 ∧
    Progression.W P 10 23 = 5579641733236934728418625499724797 / 534362651099136 * ρ ^ 5 ∧
    Progression.W P 10 24 = 158198370737126374616792404749175 / 11132555231232 * ρ ^ 4 ∧
    Progression.W P 10 25 = 808498765464875573855855213125 / 51539607552 * ρ ^ 3 ∧
    Progression.W P 10 26 = 32582026444278406976040607822375 / 2473901162496 * ρ ^ 2 ∧
    Progression.W P 10 27 = 1027513690450564873327925278125 / 137438953472 * ρ ^ 1 ∧
    Progression.W P 10 28 = 591598791471537351310017584375 / 274877906944 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz (i : ℕ) : q P 0 i = 0 := normalized_unstable P 0 [i] 0 (by simp [Stable])
  have uA := rawChild_shell P (g := 10) (m := 25) (t := 1) (by decide) (by decide)
  have uB := rawChild_shell P (g := 10) (m := 24) (t := 2) (by decide) (by decide)
  have uC := rawChild_shell P (g := 10) (m := 23) (t := 3) (by decide) (by decide)
  have uD := rawChild_shell P (g := 10) (m := 22) (t := 4) (by decide) (by decide)
  have uE := rawChild_shell P (g := 10) (m := 21) (t := 5) (by decide) (by decide)
  have uF := rawChild_shell P (g := 10) (m := 20) (t := 6) (by decide) (by decide)
  have uG := rawChild_shell P (g := 10) (m := 19) (t := 7) (by decide) (by decide)
  have uH := rawChild_shell P (g := 10) (m := 18) (t := 8) (by decide) (by decide)
  have uI := rawChild_shell P (g := 10) (m := 17) (t := 9) (by decide) (by decide)
  have uJ := rawChild_shell P (g := 10) (m := 16) (t := 10) (by decide) (by decide)
  have uK := rawChild_shell P (g := 10) (m := 15) (t := 11) (by decide) (by decide)
  have uL := rawChild_shell P (g := 10) (m := 14) (t := 12) (by decide) (by decide)
  have uM := rawChild_shell P (g := 10) (m := 13) (t := 13) (by decide) (by decide)
  have uN := rawChild_shell P (g := 10) (m := 12) (t := 14) (by decide) (by decide)
  have uO := rawChild_shell P (g := 10) (m := 11) (t := 15) (by decide) (by decide)
  have uP := rawChild_shell P (g := 10) (m := 10) (t := 16) (by decide) (by decide)
  have uQ := rawChild_shell P (g := 10) (m := 9) (t := 17) (by decide) (by decide)
  have uR := rawChild_shell P (g := 10) (m := 8) (t := 18) (by decide) (by decide)
  have uS := rawChild_shell P (g := 10) (m := 7) (t := 19) (by decide) (by decide)
  have uT := rawChild_shell P (g := 10) (m := 6) (t := 20) (by decide) (by decide)
  have uU := rawChild_shell P (g := 10) (m := 5) (t := 21) (by decide) (by decide)
  have uV := rawChild_shell P (g := 10) (m := 4) (t := 22) (by decide) (by decide)
  have uW := rawChild_shell P (g := 10) (m := 3) (t := 23) (by decide) (by decide)
  have uX := rawChild_shell P (g := 10) (m := 2) (t := 24) (by decide) (by decide)
  have uY := rawChild_shell P (g := 10) (m := 1) (t := 25) (by decide) (by decide)
  have uZ := rawChild_shell P (g := 10) (m := 0) (t := 26) (by decide) (by decide)
  simp (disch := decide) only [rawChild, markedPair, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hq, hz, q_high,
    low_pair_swap, low_q_one, low_q_two, low_q_three, low_q_four, low_q_five, low_q_genus6,
    low_q_genus7, low_q_genus8, low_q_genus9, genus9_omega_0, genus9_omega_1, genus9_omega_2,
    genus9_omega_3, genus9_omega_4, genus9_omega_5, genus9_omega_6, genus9_omega_7,
    genus9_omega_8, genus9_omega_9, genus9_omega_10, genus9_omega_11, genus9_omega_12,
    genus9_omega_13, genus9_omega_14, genus9_omega_15, genus9_omega_16, genus9_omega_17,
    genus9_omega_18, genus9_omega_19, genus9_omega_20, genus9_omega_21, genus9_omega_22,
    mul_zero, zero_mul, zero_add, add_zero]
    at uA uB uC uD uE uF uG uH uI uJ uK uL uM uN uO uP uQ uR uS uT uU uV uW uX uY uZ
  simp (disch := decide) only [W_eq]
  repeat' constructor
  · linear_combination uA / 2
  · linear_combination uB / 2
  · linear_combination uC / 2
  · linear_combination uD / 2
  · linear_combination uE / 2
  · linear_combination uF / 2
  · linear_combination uG / 2
  · linear_combination uH / 2
  · linear_combination uI / 2
  · linear_combination uJ / 2
  · linear_combination uK / 2
  · linear_combination uL / 2
  · linear_combination uM / 2
  · linear_combination uN / 2
  · linear_combination uO / 2
  · linear_combination uP / 2
  · linear_combination uQ / 2
  · linear_combination uR / 2
  · linear_combination uS / 2
  · linear_combination uT / 2
  · linear_combination uU / 2
  · linear_combination uV / 2
  · linear_combination uW / 2
  · linear_combination uX / 2
  · linear_combination uY / 2
  · linear_combination uZ / 2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

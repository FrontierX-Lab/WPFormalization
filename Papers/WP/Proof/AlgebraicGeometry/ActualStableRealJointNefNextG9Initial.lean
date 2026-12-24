import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG9Inverse

/-! Genus 9. Recover the initial values and the one-point row. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem origin_7 :
    normalized P 7 [0,0] 0 = 80565357528548495328678690070842819521 /
      8529508125166459259593949184000000 * ρ ^ 20 := by
  have h := low_zero_proj P (g := 7) (by decide)
  simp (disch := decide) only [F, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.reduceAdd, low_pair_excess, low_K_vals, kernel_to_5, kernel_to_6, kernel_to_7,
    kernel_to_8, genus7_omega_0, genus7_omega_1, genus7_omega_2, mul_zero, add_zero] at h
  linear_combination h

theorem genus8_bottom :
    Progression.W P 8 0 = 0 ∧
    Progression.W P 8 1 = 0 ∧
    Progression.W P 8 2 = 941459401464045633642563815764724896349 /
      198687365739171639223482580992000000 * ρ ^ 20 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz : q P 0 0 = 0 := normalized_unstable P 0 [0] 0 (by simp [Stable])
  simp (disch := decide) only [W_eq]
  norm_num [normalizedChildren, selected, Finset.sum_range_succ, hq, hz, origin_7, low_q_one,
    low_q_two, low_q_three, low_q_four, low_q_five, low_q_genus6, low_q_genus7]
  ring

theorem low_q_genus8 :
    q P 8 0 = 51097859613695448671965042407064732635199 / 4003182480078124879169426817024000000
      * ρ ^ 22 ∧
    q P 8 1 = 375424486126642864970723971272458377219637 / 6004773720117187318754140225536000000
      * ρ ^ 21 ∧
    q P 8 2 = 56293380405019069116066201523548892891 / 186628553849796031662910341120000 * ρ ^
      20 ∧
    q P 8 3 = 12096891767472607468022674657235323924913 / 8578248171595981883934486036480000 * ρ
      ^ 19 ∧
    q P 8 4 = 145373909305414481886932631922937407511 / 22802360902700642966333030400000 * ρ ^
      18 ∧
    q P 8 5 = 33173819579324869281508228496574071 / 1193216164453199527280640000 * ρ ^ 17 ∧
    q P 8 6 = 909309032244494155334176394233559 / 7798798460478428282880000 * ρ ^ 16 ∧
    q P 8 7 = 201368424103523620157466509863777 / 429656026294876372992000 * ρ ^ 15 ∧
    q P 8 8 = 19483843164139919946863004901667 / 10831664528442261504000 * ρ ^ 14 ∧
    q P 8 9 = 22619656550281519246038499014259 / 3446438713595265024000 * ρ ^ 13 ∧
    q P 8 10 = 57191398125069088507844692247 / 2524863526443417600 * ρ ^ 12 ∧
    q P 8 11 = 46402767941702117339654131523 / 631215881610854400 * ρ ^ 11 ∧
    q P 8 12 = 803667181342286801805305977 / 3606947894919168 * ρ ^ 10 ∧
    q P 8 13 = 41780117951316781500465581 / 66795331387392 * ρ ^ 9 ∧
    q P 8 14 = 35851464751483940891047867 / 22265110462464 * ρ ^ 8 ∧
    q P 8 15 = 1160978028734641620644717 / 309237645312 * ρ ^ 7 ∧
    q P 8 16 = 804478077882111831183073 / 103079215104 * ρ ^ 6 ∧
    q P 8 17 = 730311653930464838099945 / 51539607552 * ρ ^ 5 ∧
    q P 8 18 = 1125929355778529887469885 / 51539607552 * ρ ^ 4 ∧
    q P 8 19 = 117917732346249733122225 / 4294967296 * ρ ^ 3 ∧
    q P 8 20 = 113249864930226426276875 / 4294967296 * ρ ^ 2 ∧
    q P 8 21 = 36941193545675628834625 / 2147483648 * ρ ^ 1 ∧
    q P 8 22 = 12277353837189093778125 / 2147483648 := by
  simp (disch := decide) only [q_from_W, recoverAt, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, inverse_4, inverse_5, inverse_6,
    inverse_7, inverse_8, genus8_bottom, genus8_scale, mul_zero, add_zero]
  repeat' constructor
  all_goals ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

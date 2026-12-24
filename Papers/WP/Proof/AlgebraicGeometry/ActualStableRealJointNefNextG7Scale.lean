import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextG7Jets

/-! Genus 7. Evaluate the one-point denominators by genus splitting. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open Progression
variable (P : PsiTheory)

local notation "ρ" => (Real.pi ^ 2 / 2)

theorem genus7_scale :
    Progression.W P 7 3 = 13932980652479251144442452108679 / 8866868280886138031308800000 * ρ ^
      16 ∧
    Progression.W P 7 4 = 290311368217906782947506751999 / 26389488931208744140800000 * ρ ^ 15 ∧
    Progression.W P 7 5 = 17015480617782432422263277543 / 258358632892952739840000 * ρ ^ 14 ∧
    Progression.W P 7 6 = 28247477428658608731873914221 / 79968148276390133760000 * ρ ^ 13 ∧
    Progression.W P 7 7 = 1535883612896504524539540827 / 888534980848779264000 * ρ ^ 12 ∧
    Progression.W P 7 8 = 690301430698218149886101659 / 88853498084877926400 * ρ ^ 11 ∧
    Progression.W P 7 9 = 17406825565131330842696671 / 542451148259328000 * ρ ^ 10 ∧
    Progression.W P 7 10 = 3292533199570654508119961 / 27122557412966400 * ρ ^ 9 ∧
    Progression.W P 7 11 = 228936323009772600305077 / 547930452787200 * ρ ^ 8 ∧
    Progression.W P 7 12 = 73933159678086120491 / 57076088832 * ρ ^ 7 ∧
    Progression.W P 7 13 = 77562153789264228373 / 21743271936 * ρ ^ 6 ∧
    Progression.W P 7 14 = 186108651507914276287 / 21743271936 * ρ ^ 5 ∧
    Progression.W P 7 15 = 126227917187072280385 / 7247757312 * ρ ^ 4 ∧
    Progression.W P 7 16 = 968782009817466845 / 33554432 * ρ ^ 3 ∧
    Progression.W P 7 17 = 7364777579720185625 / 201326592 * ρ ^ 2 ∧
    Progression.W P 7 18 = 264271036825921125 / 8388608 * ρ ^ 1 ∧
    Progression.W P 7 19 = 464259929559050625 / 33554432 := by
  have hq (j i : ℕ) : normalized P j [i] 0 = q P j i := rfl
  have hz (i : ℕ) : q P 0 i = 0 := normalized_unstable P 0 [i] 0 (by simp [Stable])
  have h3 := rawChild_shell P (g := 7) (m := 16) (t := 1) (by decide) (by decide)
  have h4 := rawChild_shell P (g := 7) (m := 15) (t := 2) (by decide) (by decide)
  have h5 := rawChild_shell P (g := 7) (m := 14) (t := 3) (by decide) (by decide)
  have h6 := rawChild_shell P (g := 7) (m := 13) (t := 4) (by decide) (by decide)
  have h7 := rawChild_shell P (g := 7) (m := 12) (t := 5) (by decide) (by decide)
  have h8 := rawChild_shell P (g := 7) (m := 11) (t := 6) (by decide) (by decide)
  have h9 := rawChild_shell P (g := 7) (m := 10) (t := 7) (by decide) (by decide)
  have h10 := rawChild_shell P (g := 7) (m := 9) (t := 8) (by decide) (by decide)
  have h11 := rawChild_shell P (g := 7) (m := 8) (t := 9) (by decide) (by decide)
  have h12 := rawChild_shell P (g := 7) (m := 7) (t := 10) (by decide) (by decide)
  have h13 := rawChild_shell P (g := 7) (m := 6) (t := 11) (by decide) (by decide)
  have h14 := rawChild_shell P (g := 7) (m := 5) (t := 12) (by decide) (by decide)
  have h15 := rawChild_shell P (g := 7) (m := 4) (t := 13) (by decide) (by decide)
  have h16 := rawChild_shell P (g := 7) (m := 3) (t := 14) (by decide) (by decide)
  have h17 := rawChild_shell P (g := 7) (m := 2) (t := 15) (by decide) (by decide)
  have h18 := rawChild_shell P (g := 7) (m := 1) (t := 16) (by decide) (by decide)
  have h19 := rawChild_shell P (g := 7) (m := 0) (t := 17) (by decide) (by decide)
  simp (disch := decide) only [rawChild, markedPair, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, hq, hz, q_high,
    low_pair_swap, low_q_one, low_q_two, low_q_three, low_q_four, low_q_five, low_q_genus6,
    genus6_omega_0, genus6_omega_1, genus6_omega_2, genus6_omega_3, genus6_omega_4,
    genus6_omega_5, genus6_omega_6, genus6_omega_7, genus6_omega_8, mul_zero, zero_mul,
    zero_add, add_zero] at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  simp (disch := decide) only [W_eq]
  repeat' constructor
  · linear_combination h3 / 2
  · linear_combination h4 / 2
  · linear_combination h5 / 2
  · linear_combination h6 / 2
  · linear_combination h7 / 2
  · linear_combination h8 / 2
  · linear_combination h9 / 2
  · linear_combination h10 / 2
  · linear_combination h11 / 2
  · linear_combination h12 / 2
  · linear_combination h13 / 2
  · linear_combination h14 / 2
  · linear_combination h15 / 2
  · linear_combination h16 / 2
  · linear_combination h17 / 2
  · linear_combination h18 / 2
  · linear_combination h19 / 2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

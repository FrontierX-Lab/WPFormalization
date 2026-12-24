import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticSeedLast
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticComplete

/-! Equivalence at the original geometric DVV type after removing balanced partitions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

open Descendant Universal WP.Analysis.DifferentialPolynomials

private theorem transfer (h : Seed) (m : ℤ) (d : List ℤ)
    (hd : ∀ i ∈ (m+1) :: d, 2 ≤ i)
    (he : defect topologicalPsiTheory 4 (0 :: (m+1) :: d) = 0) :
    Quartic.test m d := by
  let P := topologicalPsiTheory
  unfold Quartic.test
  dsimp only
  rw [sub_eq_zero.mp he,lower_boundary P 4 (by decide) (through_three P h)]
  exact numerical_boundary P 4 (by decide) _ hd

theorem seed_nine (h : Seed) : Quartic.Nine := by
  exact ⟨transfer h 8 [3] (by norm_num) (value_read_8_3 topologicalPsiTheory h),
    transfer h 7 [4] (by norm_num) (value_read_7_4 topologicalPsiTheory h),
    transfer h 7 [3,2] (by norm_num) (value_read_7_3_2 topologicalPsiTheory h),
    transfer h 6 [4,2] (by norm_num) (value_read_6_4_2 topologicalPsiTheory h),
    transfer h 6 [3,3] (by norm_num) (value_read_6_3_3 topologicalPsiTheory h),
    transfer h 6 [3,2,2] (by norm_num) (value_read_6_3_2_2 topologicalPsiTheory h),
    transfer h 5 [4,3] (by norm_num) (value_read_5_4_3 topologicalPsiTheory h),
    transfer h 5 [3,3,2] (by norm_num) (value_read_5_3_3_2 topologicalPsiTheory h),
    transfer h 5 [3,2,2,2] (by norm_num) (value_read_5_3_2_2_2 topologicalPsiTheory h)⟩

/-- The separated-exponent tests in each genus; ten extra tests occur only at genus five. -/
def Separated : Prop := ∀ g : ℕ, 5 ≤ g → Slope.MixedTests g

theorem separated_agree (h : Ten) (ha : Separated) (P : PsiTheory)
    (g : ℕ) (d : List ℤ) : geometricPsi g d = P.psi g d := by
  have hs : Seed := ⟨ha 5 le_rfl,h⟩
  induction g using Nat.strong_induction_on generalizing d with
  | h g ih =>
    by_cases hg : g < 4
    · exact through_three P hs g hg d
    by_cases he : g = 4
    · subst g
      exact Quartic.agree (first_primitive hs) (seed_nine hs) P d
    exact Slope.mixed_layer P g (by omega) (fun j hj e => ih j hj e) (ha g (by omega)) d

theorem from_five_iff : Quartic.FromFive ↔ Ten ∧ Separated := by
  constructor
  · intro h
    constructor
    · apply ten_of_tests
      exact fun m d hm hd ht hr => h 5 m d le_rfl hm hd ht (.inl hr)
    intro g hg m d hm hd ht hr
    obtain ⟨i,hi,h₃,_⟩ := hr
    exact h g m d hg hm hd ht (.inl ⟨i,hi,h₃⟩)
  rintro ⟨h,ha⟩ g m d hg hm hd _ _
  let P := topologicalPsiTheory
  let L := (m + 1) :: d
  change (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) = boundary geometricPsi g L
  rw [separated_agree h ha P,lower_boundary P g (by omega) (fun j _ => separated_agree h ha P j)]
  apply numerical_boundary P g (by omega)
  intro i hi
  rcases List.mem_cons.mp hi with rfl|ht
  · omega
  exact (hd i ht).1

theorem actual_dvv_iff_separated :
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) → 2 ≤ complexity g (d.length + 1) →
      weighted geometricPsi g ((pivot : ℤ) :: d) = dvvRHS geometricPsi g pivot d) ↔
      Ten ∧ Separated :=
  actual_dvv_iff_from_five.trans from_five_iff

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quintic

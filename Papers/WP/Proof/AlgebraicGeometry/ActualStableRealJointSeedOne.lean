import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedAuxiliary

/-! One retained marking leaves only the self-node term in every closed genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


theorem two_zero (g : ℕ) : geometricPsi g [0,0] = 0 := by
  apply geometricPsi_vanish
  right
  right
  simp only [List.sum_cons, List.sum_nil, zero_add, List.length_cons, List.length_nil]
  omega

theorem oriented_one (g : ℕ) (a : ℤ) (ha : 0 ≤ a) : Separating.oriented g [a] = 0 := by
  rw [← Separating.half g [a] (by simp) (by simpa)]
  unfold Separating.ordered
  rw [Finset.sum_eq_zero, mul_zero]
  intro j hj
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [dite_eq_left (Finset.mem_Ioo.mp hj),
    Separating.piece_value [a] I (Finset.mem_Ioo.mp hj) (by simpa)]
  by_cases he : 0 ∈ I <;> simp [WP.selected, he, two_zero]

theorem unordered_one (g : ℕ) (hg : 2 ≤ g) (a : ℤ) (ha : 0 ≤ a) :
    Loop.unordered g [a] = geometricPsi (g-1) [a-4] / 2 := by
  rw [Loop.unordered_eq g [a] (by simpa), zeros_one _ _ (by omega)]
  norm_num

theorem cotangent_one (g : ℕ) (hg : 2 ≤ g) (a : ℤ) (ha : 0 ≤ a) :
    Loop.cotangentTest g [a] hg = 2 * (g:ℝ) * geometricPsi g [a-1] := by
  rw [Loop.cotangentTest_eq _ _ hg (by simpa), geometricPsi_dilaton _ _
    (by unfold WP.Stable; omega)]
  have he := zeros_one g 1 (by omega) a
  norm_num at he
  rw [he]
  norm_num

theorem boundary_one (g : ℕ) (hg : 2 ≤ g) (a : ℤ) (ha : 0 ≤ a) :
    boundary geometricPsi g [a] = geometricPsi (g-1) [a-4] / 12 := by
  rw [Loop.boundary_eq g [a] (by simp) (by simpa), unordered_one g hg a ha,
    oriented_one g a ha]
  ring

theorem primitive_four : boundary geometricPsi 2 [5] = 1 / 288 := by
  rw [boundary_one 2 (by decide) 5 (by decide)]
  norm_num [geometricPsi_base_one]

theorem loop_four : Loop.unordered 2 [5] = 1 / 48 := by
  rw [unordered_one 2 (by decide) 5 (by decide)]
  norm_num [geometricPsi_base_one]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedIntegrals

/-! Compute the actual cotangent side of the three clutching comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


theorem cotangent_four :
    Loop.cotangentTest 2 [5] (by decide) = 4 * geometricPsi 2 [4] := by
  rw [cotangent_one 2 (by decide) _ (by decide)]
  norm_num

theorem cotangent_pair :
    Loop.cotangentTest 2 [4,2] (by decide) =
      5 * (geometricPsi 2 [2,3] + 3 * geometricPsi 2 [4]) := by
  have he : geometricPsi 2 [3,2] = geometricPsi 2 [2,3] :=
    geometricPsi_symmetry _ _ _ (List.Perm.swap _ _ _)
  have h₁ : geometricPsi 2 [4,1] = geometricPsi 2 [1,4] :=
    geometricPsi_symmetry _ _ _ (List.Perm.swap _ _ _)
  rw [Loop.cotangentTest_eq _ _ _ (by norm_num), geometricPsi_dilaton _ _ (by decide),
    geometricPsi_string _ _ (by decide)]
  norm_num [Finset.sum_range_succ, he, h₁, geometricPsi_dilaton 2 [4] (by decide)]

theorem cotangent_triple :
    Loop.cotangentTest 2 [3,2,2] (by decide) =
      6 * (geometricPsi 2 [2,2,2] + 8 * geometricPsi 2 [2,3]) := by
  have he : geometricPsi 2 [3,2] = geometricPsi 2 [2,3] :=
    geometricPsi_symmetry _ _ _ (List.Perm.swap _ _ _)
  have h₁ : geometricPsi 2 [3,1,2] = geometricPsi 2 [1,3,2] :=
    geometricPsi_symmetry _ _ _ (List.Perm.swap _ _ _)
  have h₂ : geometricPsi 2 [3,2,1] = geometricPsi 2 [1,3,2] :=
    geometricPsi_symmetry _ _ _ (List.perm_middle (l₁ := [3,2]) (l₂ := []))
  rw [Loop.cotangentTest_eq _ _ _ (by norm_num), geometricPsi_dilaton _ _ (by decide),
    geometricPsi_string _ _ (by decide)]
  norm_num [Finset.sum_range_succ, he, h₁, h₂,
    geometricPsi_dilaton 2 [3,2] (by decide)]
  ring

theorem clutch_iff_integrals :
    (Loop.cotangentTest 2 [5] (by decide) = boundary geometricPsi 2 [5] ∧
     Loop.cotangentTest 2 [4,2] (by decide) = boundary geometricPsi 2 [4,2] ∧
     Loop.cotangentTest 2 [3,2,2] (by decide) = boundary geometricPsi 2 [3,2,2]) ↔
      SeedIntegrals := by
  rw [cotangent_four, cotangent_pair, cotangent_triple, primitive_four, primitive_pair,
    primitive_triple, seed_values]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

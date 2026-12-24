import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedCotangent

/-! The numerical targets follow from the calculated lower-genus clutching integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


open WP.Analysis.DifferentialPolynomials

theorem lower_two : Lower topologicalPsiTheory 2 :=
  fun _ hj d => geometricPsi_low_genus (by omega) d

theorem numerical_tests (L : List ℤ) (hL : ∀ k ∈ L, 2 ≤ k) :
    (2 * (2 : ℝ) + L.length - 1) * topologicalPsiTheory.psi 2 (0 :: L) =
      boundary geometricPsi 2 L := by
  rw [lower_boundary topologicalPsiTheory 2 (by decide) lower_two]
  exact numerical_boundary topologicalPsiTheory 2 (by decide) L hL

local notation "T" => topologicalPsiTheory

theorem model_four : (T).psi 2 [4] = 1/1152 := by
  have h := numerical_tests [5] (by norm_num)
  rw [primitive_four, (T).string _ _ (by decide)] at h
  norm_num [-topologicalPsiTheory_psi, Finset.sum_range_succ] at h
  linarith

theorem model_pair : (T).psi 2 [2,3] = 29/5760 := by
  have he : (T).psi 2 [3,2] = (T).psi 2 [2,3] :=
    (T).symmetry _ _ _ (List.Perm.swap _ _ _)
  have h₁ : (T).psi 2 [4,1] = (T).psi 2 [1,4] :=
    (T).symmetry _ _ _ (List.Perm.swap _ _ _)
  have h := numerical_tests [4,2] (by norm_num)
  rw [primitive_pair, (T).string _ _ (by decide)] at h
  norm_num [-topologicalPsiTheory_psi, Finset.sum_range_succ, he, h₁,
    (T).dilaton 2 [4] (by decide), model_four] at h
  linarith

theorem model_triple : (T).psi 2 [2,2,2] = 7/240 := by
  have he : (T).psi 2 [3,2] = (T).psi 2 [2,3] :=
    (T).symmetry _ _ _ (List.Perm.swap _ _ _)
  have h₁ : (T).psi 2 [3,1,2] = (T).psi 2 [1,3,2] :=
    (T).symmetry _ _ _ (List.Perm.swap _ _ _)
  have h₂ : (T).psi 2 [3,2,1] = (T).psi 2 [1,3,2] :=
    (T).symmetry _ _ _ (List.perm_middle (l₁ := [3,2]) (l₂ := []))
  have h := numerical_tests [3,2,2] (by norm_num)
  rw [primitive_triple, (T).string _ _ (by decide)] at h
  norm_num [-topologicalPsiTheory_psi, Finset.sum_range_succ, he, h₁, h₂,
    (T).dilaton 2 [3,2] (by decide), model_pair] at h
  linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

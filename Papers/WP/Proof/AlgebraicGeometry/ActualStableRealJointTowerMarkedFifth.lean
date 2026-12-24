import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedGap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTowerMarkedSolve
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstActual

/-! The remaining single two-mark coefficient determines all fifth-genus descendants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis

open Universal WP.Analysis.DifferentialPolynomials

open Descendant
open WP.External.TopPairing (insertionCoeff)

local notation "P" => topologicalPsiTheory

private theorem fixed (h1 : ∀ n : ℕ, mixedGap P 5 (1 :: List.replicate n 0) (12 + n) = 0) :
    Fixed (signed P 5) := by
  obtain ⟨a,b,c,d⟩ := Universal.top_four P 5 (by decide)
  have he (v : List ℤ) (k : ℕ) :
      (List.replicate k 2 ++ v).Perm (v ++ List.replicate k 2) := List.perm_append_comm
  have ht : defect P 5 [11,3] = 0 := Tower.marked_defect P 5 (by decide) h1
  have hu : defect P 5 [11,2,2] = 0 := (Tower.primitive P 5 (by decide)).symm.trans ht
  refine ⟨sub_eq_zero.mpr a,sub_eq_zero.mpr (use_permutation P (he [3] 10) b),
    sub_eq_zero.mpr (use_permutation P (he [4] 9) c),
    sub_eq_zero.mpr (use_permutation P (he [3,3] 8) d),sub_eq_zero.mpr ?_,sub_eq_zero.mpr ?_,
    ?_,?_⟩
  · exact Universal.pair P 5 (by decide)
  · exact Universal.single P 5 (by decide)
  · exact (defect_perm P 5 [3,11] [11,3] (by decide)).trans ht
  · exact (defect_perm P 5 [2,2,11] [11,2,2] (by decide)).trans hu

private theorem double_exact :
    reading (signed P 5) insertionCoeff doubleWeight = mixedGap P 5 [1, 1] 12 := by
  rw [reading,mixedGap]
  apply Finset.sum_congr rfl
  intro l _
  have hs (d : List ℤ) : Stable 5 d.length := by unfold Stable; omega
  simp only [signed,List.cons_append,List.nil_append,List.map_cons]
  change _ = defect P 5 (1 :: 1 :: (backgroundDegrees l).map Int.ofNat) * KMZ.mass l
  rw [defect_one P _ _ (hs _),defect_one P _ _ (hs _),List.length_cons,List.length_map,
    backgroundDegrees_length,KMZ.mass]
  simp only [factor,doubleWeight,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

private theorem pivot_and_top :
    defect P 5 [4, 4, 4, 4] = 62208 * mixedGap P 5 [1, 1] 12 ∧
      (defect P 5 [4, 4, 4, 4] = 0 → AtTop (signed P 5)) := by
  have h1 (n : ℕ) : mixedGap P 5 (1 :: List.replicate n 0) (12 + n) = 0 := by
    rw [show 12+n = WP.dimension 5 (n+1)-1 by unfold WP.dimension; omega]
    exact Cubic.geometric_axis_gap 5 (by decide) n 1 (by unfold WP.dimension; omega)
  have h2 (n : ℕ) : mixedGap P 5 (2 :: List.replicate n 0) (11 + n) = 0 := by
    rw [show 11+n = WP.dimension 5 (n+1)-2 by unfold WP.dimension; omega]
    exact Cubic.geometric_axis_gap 5 (by decide) n 2 (by unfold WP.dimension; omega)
  have h3 (n : ℕ) : mixedGap P 5 (3 :: List.replicate n 0) (10 + n) = 0 := by
    rw [show 10+n = WP.dimension 5 (n+1)-3 by unfold WP.dimension; omega]
    exact Cubic.geometric_axis_gap 5 (by decide) n 3 (by unfold WP.dimension; omega)
  have h := solve (signed P 5) (fixed h1) (fun a b c e x y => by
    rw [evaluate_eq]
    exact marked_reading P h1 h2 h3 a b c e x y)
  rw [evaluate_eq,double_exact] at h
  exact h

theorem pivot :
    defect P 5 [4, 4, 4, 4] = 62208 * mixedGap P 5 [1, 1] 12 := pivot_and_top.1

theorem agreement (hf : mixedGap P 5 [1, 1] 12 = 0) (d : List ℤ) :
    geometricPsi 5 d = topologicalPsiTheory.psi 5 d := by
  exact of_top P (pivot_and_top.2 (by rw [pivot,hf,mul_zero])) d

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.FifthAxis

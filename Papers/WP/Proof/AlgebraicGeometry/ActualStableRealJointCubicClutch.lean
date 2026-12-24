import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPZeroSeed

/-! The two boundary contributions at the genus-three test with degrees five and four. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.AlgebraicGeometry.MarkedCurves.Clutch
open Descendant

open Finset

theorem separating_54 : Separating.oriented 3 [5,4] = 0 := by
  have he : ((range 2).powerset.filter (0 ∈ ·)) = {{0},{0,1}} := by decide
  rw [Separating.oriented, show ([5,4] : List ℤ).length = 2 from rfl, he]
  refine sum_eq_zero fun j hj => sum_eq_zero fun I hI => ?_
  rw [Separating.value, dite_eq_left (mem_Ioo.mp hj),
    Separating.piece_value _ _ _ (by norm_num)]
  apply mul_eq_zero_of_left
  rw [mem_insert, mem_singleton] at hI
  rcases hI with rfl|rfl
  · change geometricPsi j [0,0,5] = 0
    exact geometricPsi_vanish _ _ (.inr (.inr (by simp; omega)))
  change geometricPsi j [0,0,5,4] = 0
  exact geometricPsi_vanish _ _ (.inr (.inr (by simp; omega)))

private def pair (k : ℕ) (a b : ℤ) : ℝ :=
  geometricPsi 2 (List.replicate k 0 ++ [a,b])

private theorem pair_succ (k : ℕ) (a b : ℤ) :
    pair (k+1) a b = pair k (a-1) b + pair k a (b-1) := by
  rw [pair, string_auxiliary 2 k _ (by decide) (by simp)]
  simp [pair, sum_range_succ]

theorem normalization_54 : geometricPsi 2 [0,0,0,0,5,4] = 37 / 576 := by
  obtain ⟨h4,h23,_⟩ := seed_values.mp OnePoint.actual_seed
  have h14 : geometricPsi 2 [1,4] = 3 / 1152 := by
    rw [geometricPsi_dilaton 2 [4] (by decide),h4]
    norm_num
  have h41 := (geometricPsi_symmetry 2 [4,1] [1,4] (List.Perm.swap _ _ [])).trans h14
  have h32 := (geometricPsi_symmetry 2 [3,2] [2,3] (List.Perm.swap _ _ [])).trans h23
  have h50 : geometricPsi 2 [5,0] = 1 / 1152 := by
    rw [geometricPsi_symmetry 2 [5,0] [0,5] (List.Perm.swap _ _ []),
      geometricPsi_string 2 [5] (by decide)]
    norm_num [h4]
  change pair 4 5 4 = _
  simp only [pair_succ 3, pair_succ 2, pair_succ 1, pair_succ 0]
  norm_num [pair, h14, h23, h32, h41, h50]

theorem unordered_54 : Loop.unordered 3 [5,4] = 37 / 1152 := by
  rw [Loop.unordered_eq 3 _ (by norm_num)]
  change geometricPsi 2 [0,0,0,0,5,4] / 2 = _
  rw [normalization_54]
  norm_num

theorem boundary_54 : boundary geometricPsi 3 [5,4] = 37 / 6912 := by
  rw [Loop.boundary_eq 3 [5,4] (by simp) (by norm_num), unordered_54, separating_54]
  norm_num

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineTests
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineSample

/-! The genus-four upper pairing relation coupling two distinct boundary tests. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

set_option maxHeartbeats 6000000 in
-- Seven integer specializations, each with thirty products of the normalized kernels.
private theorem sample_pair (v : List ℕ → ℝ) (hf : Fixed v)
    (he : ∀ x y, evaluate v x y = 0) : v [2,2,8] = v [3,8] := by
  obtain ⟨p0,_,p2,_,p21,p29⟩ := hf
  have a := he 3 0
  have b := he 1 0
  have c := he 2 0
  have e := he 3 3
  have f := he (-2) (-2)
  have g := he (-1) (-1)
  have h := he 2 2
  norm_num [evaluate,factor,recK,Nat.factorial] at a b c e f g h
  linear_combination
    a / 6480 + b / 240 - c / 960 + e / 72900 + f / 9600 - g / 180 - h / 5760 -
      50 * p29 - p0 / 2721600 + p2 / 10800 - 12 * p21

private theorem string (P : PsiTheory) (d : List ℤ) :
    defect P 4 (0 :: d) =
      ∑ i ∈ Finset.range d.length, defect P 4 (d.set i (d[i]! - 1)) := by
  have hs : Stable 4 d.length := by unfold Stable; omega
  simp only [defect,Finset.sum_sub_distrib,geometricPsi_string 4 d hs,P.string 4 d hs]

private theorem vanish_one (P : PsiTheory) :
    defect P 4 [1,2,9] = 0 := by
  have hp := Universal.pair P 4 (by decide)
  norm_num at hp
  rw [defect,geometricPsi_dilaton 4 _ (by decide),P.dilaton 4 _ (by decide),hp,sub_self]

theorem upper_pair (P : PsiTheory) :
    defect P 4 [0,9,3] = defect P 4 [0,9,2,2] := by
  have h := sample_pair _ (fixed P) (evaluate_zero P)
  have hz : defect P 4 [2,9] = 0 := by exact (fixed P).2.2.2.2.1
  have h1 := string P [9,3]
  have h2 := string P [9,2,2]
  norm_num [Finset.sum_range_succ] at h1 h2
  rw [defect_perm P 4 [8,3] [3,8] (by decide),defect_perm P 4 [9,2] [2,9] (by decide),
    hz,add_zero] at h1
  rw [defect_perm P 4 [8,2,2] [2,2,8] (by decide),
    defect_perm P 4 [9,1,2] [1,2,9] (by decide),
    defect_perm P 4 [9,2,1] [1,2,9] (by decide),vanish_one,add_zero,add_zero] at h2
  exact h1.trans (h.symm.trans h2.symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

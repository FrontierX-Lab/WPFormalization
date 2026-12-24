import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutExtraction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaCross
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Extract each connected handle coefficient after convolving the physical kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

def subpair (g a : ℕ) (d : List ℕ) :=
  ∑ u ∈ Finset.range (a-1), coeff g (u :: (a-2-u) :: d).get

theorem tested_handle_sum (g p m : ℕ) (d : List ℕ) (h : cutBound g d.length ≤ m) :
    tested p d (fun x L => x * handleSum g x L) =
      ∑ l ∈ Finset.range (m+1), kernelWeight l * subpair g (p+l) d := by
  let f := fun (a k : ℕ) (L : List ℝ) =>
    pick (a-2-k) (fun s => pick k (fun t => lifted g (t :: s :: L)))
  let F := fun (l : ℕ) (L : List ℝ) =>
    kernelWeight l * ∑ k ∈ Finset.range (p+l-1), f (p+l) k L
  unfold tested
  refine Eq.trans (extract_congr d (a := fun L => ∑ l ∈ Finset.range (m+1), F l L)
    (fun L hl _ => handle_pick g p m L (by rw [hl]; exact h))) ?_
  rw [extract_sum d _ F]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold F
  rw [extract_const,extract_sum d _ (f (p+l))]
  exact congrArg (kernelWeight l * ·) (Finset.sum_congr rfl fun k _ =>
    extract_lifted g (k :: (p+l-2-k) :: d))

theorem probed_handle (g p m : ℕ) (d : List ℕ) (h : cutBound g d.length ≤ m) :
    tested p d (fun x L => x * (1 / 2 * (if g = 0 then 0 else handleSum (g-1) x L))) =
      ∑ l ∈ Finset.range (m+1), kernelWeight l *
        (if g = 0 then 0 else 1 / 2 * subpair (g-1) (p+l) d) := by
  by_cases hg : g = 0
  · simp only [hg,ite_true,mul_zero,Finset.sum_const_zero,tested]
    have he (a : ℕ) : pick a (fun _ => 0) = 0 := (pick a).map_zero
    simp only [he]
    exact (extract d).map_zero
  have hb : cutBound (g-1) d.length ≤ m := by unfold cutBound at *; omega
  simp only [ite_eq_right hg]
  have he := tested_handle_sum (g-1) p m d hb
  rw [show (fun (x : ℝ) (L : List ℝ) => x * (1/2 * handleSum (g-1) x L)) =
    fun x L => 1/2 * (x * handleSum (g-1) x L) from funext fun _ => funext fun _ =>
      mul_left_comm _ _ _]
  simp only [tested,pick_const,extract_const] at he ⊢
  rw [he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

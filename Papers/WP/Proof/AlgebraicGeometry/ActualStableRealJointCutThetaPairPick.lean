import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFiniteComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutThetaSingle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! A positive-length coefficient probe of the two-cuff moment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

open Finset

theorem pair_pick (p u v m : ℕ) (hm : u + v + 2 ≤ m) :
    pick p (fun x => x * Moments.both u v x) =
      ∑ l ∈ range (m+1), kernelWeight l * pick (p+l) (D (u+v+2)) := by
  simp_rw [Moments.both_kernel]
  rw [pick_sum p _ (fun l x => kernelWeight l * D (u+v+2-l) x)]
  simp only [pick_const,pick_D]
  refine Eq.trans ?_ (sum_subset (s₁ := range (u+v+3))
    (s₂ := range (m+1)) (range_mono (by omega)) ?_)
  · refine sum_congr rfl fun l hl => ?_
    have := mem_range.mp hl
    simp only [show u + v + 2 - l = p ↔ u + v + 2 = p + l by omega]
  intro l _ hl
  simp only [mem_range] at hl
  simp [show u+v+2 ≠ p+l by omega]

theorem pair_sum_pick {ι : Type} (I : Finset ι) (r : ι → ℝ) (u v : ι → ℕ) (p m : ℕ)
    (hm : ∀ i ∈ I, u i + v i + 2 ≤ m) :
    pick p (fun x => x * ∑ i ∈ I, r i * Moments.both (u i) (v i) x) =
      ∑ l ∈ range (m+1), kernelWeight l *
        pick (p+l) (fun x => ∑ i ∈ I, r i * D (u i + v i + 2) x) := by
  have H (x : ℝ) :
      x * (∑ i ∈ I, r i * Moments.both (u i) (v i) x) =
        ∑ i ∈ I, r i * (x * Moments.both (u i) (v i) x) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [H]
  rw [pick_sum p _ (fun i x => r i * (x * Moments.both (u i) (v i) x))]
  have hs (a : ℕ) := pick_sum a I (fun i x => r i * D (u i + v i + 2) x)
  simp only [hs,pick_const,mul_sum]
  rw [sum_comm (s := range (m+1))]
  refine sum_congr rfl fun i hi => ?_
  rw [pair_pick p _ _ m (hm i hi),mul_sum]
  exact sum_congr rfl fun l _ => mul_left_comm _ _ _

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

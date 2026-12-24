import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBeta
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutFinite

/-! Evaluate two-cuff finite sums with both integrations justified. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Leading

variable {ι : Type} {x : ℝ}

theorem both_sum (hx : 0 < x) (I : Finset ι) (r : ι → ℝ) (u v : ι → ℕ) :
    (∫ t, ∫ s, (∑ i ∈ I, r i * (M (2*u i+1) t * M (2*v i+1) s)) *
      fourMarkedNormalizedGap x 0 (t+s) ∂pos ∂pos) =
      ∑ i ∈ I, r i * both (u i) (v i) x := by
  let f := fun (i : ι) (t s : ℝ) => M (2*u i+1) t * M (2*v i+1) s *
    fourMarkedNormalizedGap x 0 (t+s)
  have he (t : ℝ) :
      (∫ s, (∑ i ∈ I, r i * (M (2*u i+1) t * M (2*v i+1) s)) *
        fourMarkedNormalizedGap x 0 (t+s) ∂pos) = ∑ i ∈ I, r i * ∫ s, f i t s ∂pos := by
    have hh (s : ℝ) :
        (∑ i ∈ I, r i * (M (2*u i+1) t * M (2*v i+1) s)) *
          fourMarkedNormalizedGap x 0 (t+s) = ∑ i ∈ I, r i * f i t s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    simp_rw [hh]
    have hi (i : ι) (_ : i ∈ I) : Integrable (fun s => r i * f i t s) pos :=
      (fixed _ _ hx t).const_mul _
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  simp_rw [he]
  have hi (i : ι) (_ : i ∈ I) : Integrable (fun t => r i * ∫ s, f i t s ∂pos) pos :=
    (iterated _ _ hx).const_mul _
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  exact congrArg (r i * ·) (both_eval _ _ hx)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

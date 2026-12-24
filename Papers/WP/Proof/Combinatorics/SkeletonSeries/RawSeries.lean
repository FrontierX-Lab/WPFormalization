import Papers.WP.Proof.Combinatorics.SkeletonSeries.Sides
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Definitions

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
universe u v
namespace WP.V5.Stage1.SkeletonSeries
open WP.External WP.Task2.CoefficientsWindows

/-- The literal exponential generating series of SAME-G WP boundary volumes.
The source unstable-zero convention is explicit; this is not an analytic
interface, a supplied coefficient sequence or a replacement of Phi_g. -/
def rawBoundarySeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (L : Fin p → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun j => if Stable g (p+j) then
    wpVolume G g (p+j) (extendBoundaryLengths (p+j) L)/(j.factorial : ℝ) else 0)

lemma factorial_mul_raw_coeff (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p : ℕ) (L : Fin p → ℝ) (j : ℕ) :
    (j.factorial : ℝ)*PowerSeries.coeff j (rawBoundarySeries P G g p L)=
      if Stable g (p+j) then wpVolume G g (p+j) (extendBoundaryLengths (p+j) L) else 0 := by
  by_cases hs : Stable g (p+j)
  · simp only [rawBoundarySeries,PowerSeries.coeff_mk,ite_eq_left hs]
    have hj : (j.factorial : ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
    field_simp
  · simp only [rawBoundarySeries,PowerSeries.coeff_mk,ite_eq_right hs,mul_zero]

end WP.V5.Stage1.SkeletonSeries

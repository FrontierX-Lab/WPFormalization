import Papers.WP.Proof.Local.ActualOrbitalWindow.Factorial
import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Summation
import Papers.WP.Proof.Local.RootedWindowBijection.Bijection

/-! Nonnegative actual physical AH, not a tuple-fibre statistic. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.OrbitalOrderedNN
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.OrbitalPartition
open WP.V5.WindowRecords WP.V5.RootedWindows WP.V5.OrbitalWindow
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
/-- Every literal filling summand is nonnegative for a nonnegative test,
with ALL nu and the physical ell/sinh factor unchanged. -/
theorem literal_orbital_nonnegative (B:BorderedGeometry.{u,v}) (R:BoundaryRealization B)
    (f:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) :
    0≤∑alpha∈(B.curves.short T).filter (FullFilling B R),
      ∑nu∈Finset.Icc 1 ⌊T/B.curves.length alpha⌋₊,
        B.curves.length alpha*f ((nu:ℝ)*B.curves.length alpha)/
          Real.sinh ((nu:ℝ)*B.curves.length alpha/2) :=by
  apply Finset.sum_nonneg
  intro alpha _ha
  apply Finset.sum_nonneg
  intro nu _hn
  have hl:0≤B.curves.length alpha:=(B.curves.representative alpha).period_pos.le
  exact div_nonneg (mul_nonneg hl (hf _)) (Real.sinh_nonneg_iff.mpr (by positivity))

end WP.V5.OrbitalOrderedNN

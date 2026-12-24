import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZRecursion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPositiveGeometry

/-! The full transformation needs only the positive-dimensional forgetful comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

theorem actualKappaPsiTransform (f : PositiveColumns)
    (g n : ℕ) (d : Fin n → ℕ) (hs : WP.Stable g n) (hd : ∑ i, d i ≤ WP.dimension g n) :
    actualMixed hs (WP.dimension g n - ∑ i, d i) d /
      (WP.dimension g n - ∑ i, d i).factorial = geometricKappaSum g (List.ofFn d) :=
  KMZ.transform g n d hs hd fun r hr _ =>
    f.forgetful g r (by unfold WP.Stable at hs ⊢; omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

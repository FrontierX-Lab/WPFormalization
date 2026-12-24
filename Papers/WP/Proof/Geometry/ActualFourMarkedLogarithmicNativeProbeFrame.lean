import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNativeChartReadout
import Papers.WP.Proof.Geometry.ActualAbsoluteProjectivePlaneProbeFrame
import Papers.WP.Proof.Geometry.ActualFourMarkedGlobalLogarithmicLine
import Batteries.Tactic.OpenPrivate

/-! The actual global positive logarithmic line is framed by the
original homogeneous coordinate on each actual native test probe. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.OriginalMarkedCartier WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.Geometry.GlobalConormal

open private nativeResidueGround
  from Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNativeChartReadout

variable (K : Type) [Field K] {D : Type} [CommRing D]
  (i j k : Fin 3) (θ : nativeRing K j →+* D)
  (hk : IsUnit (θ (nativeLogarithmicResidueValues K i j k)))

private abbrev P := actualFourMarkedLogarithmicPlaneMap K
private abbrev q := Spec.map (CommRingCat.ofHom θ) ≫ originalLogCutChart K i j

private abbrev denominator := absoluteLogarithmicPlaneCoordinate K k

/-- The original chosen homogeneous coordinate supplies a genuine unit
frame of the original global line on this actual native test chart. -/
def actualFourMarkedLogarithmicNativeProbeFrame :
    unit (Spec (CommRingCat.of D)) ≅ (Scheme.Modules.pullback (q K i j θ)).obj
      (actualFourMarkedGlobalLogarithmicLine K) := by
  let f := q K i j θ
  let p := P K
  let C := sectionImage (f ≫ p) (denominator K k)
  have h : IsIso C := by
    unfold C f p q P
    rw [Category.assoc, actualFourMarkedLogarithmicNativeChart_probe K i j θ k hk]
    exact absoluteLogarithmicPlaneProbe_coordinate_isIso
      K (nativeResidueGround K θ) (fun l => θ (nativeLogarithmicResidueValues K i j l)) k hk
  let := h
  exact asIso C ≪≫
    ((Scheme.Modules.pullbackComp f p).app (absoluteLogarithmicPlanePositive K)).symm

end WP.Geometry.GlobalConormal

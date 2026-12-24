import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakStokes

/-! Transgression and the atlas pullback commute for arbitrary linear derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem transgress_pullback (Q A : Alt d 2) (η : Alt d 1) (L : E →L[ℝ] E) (j : ℕ) :
    transgress (Q.compContinuousLinearMap L) (A.compContinuousLinearMap L)
      (η.compContinuousLinearMap L) j = (transgress Q A η j).compContinuousLinearMap L := by
  have hp {k : ℕ} (f g : Alt d k) : f.compContinuousLinearMap L + g.compContinuousLinearMap L =
      (f + g).compContinuousLinearMap L :=
    (_root_.map_add (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (F := ℝ) (ι := Fin k) L) f g).symm
  induction j with
  | zero =>
    rw [transgress, power_pullback, actualRealContinuousWedge_compContinuousLinearMap]
    rfl
  | succ j ih =>
    rw [transgress, ih, hp Q A, actualRealContinuousWedge_compContinuousLinearMap,
      power_pullback, actualRealContinuousWedge_compContinuousLinearMap, hp]
    rfl

variable {I J : Type} {N : ℕ}

theorem Compatible.transgression {C : OpenSmoothChartArrows I J E}
    {Q A : I → E → Alt d 2} {η : I → E → Alt d 1}
    (hQ : Compatible C Q) (hη : Compatible C η) (hA : Compatible C A) (j : ℕ) :
    Compatible C (fun i x => transgress (Q i x) (A i x) (η i x) j) := by
  intro e x hx
  dsimp only
  rw [hQ e x hx, hA e x hx, hη e x hx, transgress_pullback]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

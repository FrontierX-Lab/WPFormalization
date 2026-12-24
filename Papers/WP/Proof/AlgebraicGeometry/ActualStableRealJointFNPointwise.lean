import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLiouville

/-! Local density is the continuous normalized exterior power on the actual chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

theorem chart_power (Ω : FormTwo hr) (i : Index (families hr)) (z : V)
    (hz : z ∈ (charts hr).C.chart i) (k : ℕ) :
    ((charts hr).C.symplecticPower Ω k).val.val i z = power (Ω.val.val i z) k := by
  induction k with
  | zero =>
    exact (charts hr).C.wedgeUnit_apply i hz
  | succ k ih =>
    rw [symplecticPower, closedWedge_val, wedge_apply, ih, power]

variable {m : ℕ} (W : (domains hr).FiniteCover m)

theorem chart_density (Ω : FormTwo hr) (i : Fin m) (z : V)
    (hz : (W.piece i).realWeight z ≠ 0) :
    localDensity hr W Ω i z = liouville (Ω.val.val (W.piece i).target z) := by
  have h := (W.piece i).inside ((W.piece i).supported _ hz)
  rw [localDensity,topForm,chart_power hr Ω _ _ h]
  rfl

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

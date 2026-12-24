import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassLocalArea
import Papers.WP.Proof.Geometry.V5PointedMeasured

/-! The complete filled surface with the original physical area and an
actual marked point, on either finite or infinite original input. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local instance : MeasurableSpace (FilledPoint Γ) := borel _

/-- One genuine intrinsic metric, one genuine modified area, and an exact
root on the same original filled carrier, without an incoming metric or
measure premise. -/
def groupPointed (p : FilledPoint Γ) : ProperPointedMeasured where
  Carrier := FilledPoint Γ
  metric := groupMetric Γ
  measurable := borel _
  borel := ⟨rfl⟩
  root := p
  measure := areaMeasure (groupActualWeight Γ)
  proper := groupMetric_proper Γ
  locallyFinite := group_areaMeasure_locallyFinite Γ

end WP.V5.Spectral.ActualFilledNormal

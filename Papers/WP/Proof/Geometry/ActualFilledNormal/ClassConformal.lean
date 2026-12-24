import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassPointed
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.NPSTarget

/-! The genuine infinite filled metric and area are shown to realize
the original analytic complex atlas, on exactly the same marked carrier. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold ContDiff

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original complex atlas, smooth positive coefficient, metric and
Riemannian area determine a conformal realization of the same actual point
space. This supplies the realization used in the conformal limit target. -/
def groupConformalRealization (p : FilledPoint Γ) :
    ConformalRealization (groupPointed Γ p) where
  charts := inferInstanceAs (ChartedSpace ℂ (FilledPoint Γ))
  analytic := inferInstanceAs (IsManifold 𝓘(ℂ,ℂ) ω (FilledPoint Γ))
  atlas := groupActualAtlas Γ
  weight := groupActualWeight Γ
  metric_eq := by
    intro x y
    let : MetricSpace (FilledPoint Γ) := groupMetric Γ
    change ENNReal.ofReal (dist x y) = intrinsicEDist (groupActualWeight Γ) x y
    rw [← edist_dist]
    exact groupMetric_edist Γ x y
  area_eq := rfl

end WP.V5.Spectral.ActualFilledNormal

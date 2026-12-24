import Papers.WP.Proof.Geometry.ActualRelativeCollar.AreaDensity
import Papers.WP.Proof.Analysis.MetricRelaxation

/-! Normal-slope integrals in the actual injective relative Fermi piece. -/

noncomputable section

open MeasureTheory Set WP.V5.Stage1.FermiCollar WP.V5.Spectral.RelativeCollar
open WP.V5.Spectral.CollarInflation WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Spectral.RelativeGeodesic

open WP.Analysis.MetricRelaxation

theorem actual_fermi_piece_lintegral_slope_eq
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) {ell : ℝ} (hell : 0 < ell) {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) (hinj : InjOn (actualFermiMap Γ A ell) S)
    (f : _ → ℝ) (hSlope : Measurable (localSlope f)) :
    (∫⁻ x in S, localSlope f (actualFermiMap Γ A ell x) ∂physicalFermiArea ell) =
      ∫⁻ z in actualFermiMap Γ A ell '' S, localSlope f z ∂OrbitSurface.area Γ := by
  rw [← actual_fermi_piece_map_eq Γ A ell hell S hS hinj]
  exact (lintegral_map hSlope (actual_fermi_map_continuous Γ A ell).measurable).symm

end WP.Spectral.RelativeGeodesic

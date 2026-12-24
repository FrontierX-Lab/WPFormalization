import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMartingale.PartialSums
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryBracket.ActualBracket

/-! The actual nondegenerate stationary variance scale, not a model field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryCorrectedFCLT
open Common SpineKernel StationaryPath StationaryMartingale StationaryBracket

def varianceScale (g : SpineType → ℝ) : ℝ := Real.sqrt (stationaryVariance g)

lemma actual_varianceScale_pos (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) : 0 < varianceScale g :=
  Real.sqrt_pos.mpr (actual_stationaryVariance_pos g hg hL2)

lemma actual_varianceScale_sq (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) : (varianceScale g)^2=stationaryVariance g :=
  Real.sq_sqrt (le_of_lt (actual_stationaryVariance_pos g hg hL2))

theorem actual_corrected_martingale_witness :
    ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧
      Martingale (martingaleSum g) historyFiltration stationaryRawLaw ∧ 0 < varianceScale g := by
  obtain ⟨g,hg,hL2,hM,_hD,_hpos⟩ := actual_stationary_martingale_exists
  exact ⟨g,hg,hL2,hM,actual_varianceScale_pos g hg hL2⟩

end WP.V5.Brownian.BC.StationaryCorrectedFCLT

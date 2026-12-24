import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CollapseSubsequence
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualCenteredCaps
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.NativeSpectrumPoint

/-! The centered P.2 min–max counts the actual positive spectrum. This
inserts that count into the same A-scaled spectral source used in
Theorem 18.1 and passes from a good geometry event to a shortfall bound. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.Stage1.PointPrefix WP.V5.DenseShifts WP.V5.AmbientSpectral
open WP.V5.Stage1.SupercriticalActualRates
universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
/-- A point-process version of the literal scaled operator measure.
The cutoff argument consumes only this identification and Borel measurability. -/
structure P2SpectrumReadout where
  point : ∀ g n, G.Moduli g n (fun _ => 0) → PointMeasure ℝ≥0
  toMeasure_eq : ∀ g n, 1 ≤ g → 2 ≤ n → ∀ (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)), (point g n X).toMeasure =
      actualScaledMeasure (literalFamily W hG g n hs) P g n X
  measurable : ∀ g n, Measurable (point g n)

/-- The readout is constructed on the actual complete positive spectral
list, with no cuspidal–residual splitting assumptions. -/
def nativeP2SpectrumReadout (S : SpectralGeometry H) (R : AmbientSpectralRealization A S) :
    P2SpectrumReadout W hG where
  point := nativeSourceSpectrumPointAg W hG S R
  toMeasure_eq := native_source_spectrum_point_Ag_toMeasure W hG S R
  measurable := native_source_spectrum_point_Ag_measurable W hG S R

/-- Compatibility with the previously packaged version of the same
operator measure used by the original rank theorem. -/
def classicalP2SpectrumReadout (Reg : SpectralClassicalRegularity W hG) :
    P2SpectrumReadout W hG where
  point := sourceDenseSpectrumPointAg W hG Reg
  toMeasure_eq := fun g n hg hn hs X => by
    rw [sourceDenseSpectrumPointAg_eq_source W hG Reg g n hg hn X hs,
      actualScaledPoint,packageMeasure_toMeasure]
  measurable := fun g n => (pointMeasureDilation_continuous_fixed _).measurable.comp
    (sourceDenseSpectrumPoint_measurable W hG Reg g n)

/-- No independent model spectrum intervenes between the actual
centered subspace and the original A-scaled spectral count. -/
theorem original_p2_scaled_prefix_count (readout : P2SpectrumReadout W hG) {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hs : Stable g n) (X : G.Moduli g n (fun _=>0))
    (r : ℕ) (M : ℝ≥0) (t : ℝ) (ht4 : t < 1/4)
    (hScale : supercriticalScale P g n*t ≤ (M:ℝ))
    (hCount :
      let Δ := (sourceLift W g n hs X).group
      let _ : DiscreteTopology Δ := sourceLift_discrete W g n hs X
      let _ : IsCancelSMul Δ ℍ := sourceLift_free W g n hs X
      (r:ℝ≥0∞) ≤ PartialSpectral.pointSpectralMeasure
        (ActualOperator.laplacian Δ (hG g n hs X)) (Ioc 0 t)) :
    r ≤ (readout.point g n X).count ℝ≥0 (nnrealPrefixWindow M) := by
  let Δ := (sourceLift W g n hs X).group
  let : DiscreteTopology Δ := sourceLift_discrete W g n hs X
  let : IsCancelSMul Δ ℍ := sourceLift_free W g n hs X
  let : IsFiniteMeasure (ActualPDE.surfaceArea Δ) := sourceLift_finiteArea W g n hs X
  have hLocal : (r:ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure Δ (hG g n hs X) {e | e.val ≤ t} := by
    rw [actual_lowEnergy_prefix_eq_point Δ (hG g n hs X) t ht4]
    exact hCount
  let a := supercriticalScale P g n
  let f := scaleEnergy a (supercriticalScale_nonnegative P g n)
  have hF : Measurable f := (measurable_const.mul measurable_subtype_coe).subtype_mk
  have hSub : {e : ActualOperator.LowEnergy | e.val ≤ t} ⊆ f ⁻¹' Iic M := by
    intro e he
    change a*e.val ≤ (M:ℝ)
    exact (mul_le_mul_of_nonneg_left he (supercriticalScale_nonnegative P g n)).trans hScale
  have hv : (r:ℝ≥0∞) ≤ (readout.point g n X).toMeasure (Iic M) := by
    rw [readout.toMeasure_eq g n hg hn hs X]
    change _ ≤ ((actualLowVariable (literalFamily W hG g n hs) X).map f) (Iic M)
    rw [Measure.map_apply hF measurableSet_Iic]
    exact hLocal.trans (measure_mono hSub)
  have hspec := (readout.point g n X).count_spec ℝ≥0 (nnrealPrefixWindow M)
  change (readout.point g n X).toMeasure (Iic M) = _ at hspec
  rw [hspec] at hv
  exact_mod_cast hv

/-- General good-event readout at the same actual WP law. The existence
of each native min–max subspace is still supplied by the geometry. -/
theorem original_p2_scaled_shortfall_of_events (Reg : SpectralClassicalRegularity W hG) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (r : ℕ) (M : ℝ≥0) (t : ℕ → ℝ)
    (E : ∀ g, Set (G.Moduli g (n g) (fun _=>0)))
    (hErrors : Tendsto (fun g => wpProbability G g (n g) (E g)ᶜ) atTop (𝓝 0))
    (ht : ∀ᶠ g in atTop, t g < 1/4 ∧ supercriticalScale P g (n g)*t g ≤ (M:ℝ))
    (hNative : ∀ᶠ g in atTop, ∀ hs : Stable g (n g), ∀ X ∈ E g,
      let Δ := (sourceLift W g (n g) hs X).group
      let _ : DiscreteTopology Δ := sourceLift_discrete W g (n g) hs X
      let _ : IsCancelSMul Δ ℍ := sourceLift_free W g (n g) hs X
      (r:ℝ≥0∞) ≤ PartialSpectral.pointSpectralMeasure
        (ActualOperator.laplacian Δ (hG g (n g) hs X)) (Ioc 0 (t g))) :
    Tendsto (sourceCollapsePrefixShortfall W hG Reg n r M) atTop (𝓝 0) := by
  have hBound : ∀ᶠ g in atTop, sourceCollapsePrefixShortfall W hG Reg n r M g ≤
      wpProbability G g (n g) (E g)ᶜ := by
    filter_upwards [ht,hNative,eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2]
      with g ht hg hGen hN
    have hs : Stable g (n g) := by unfold Stable; omega
    apply measure_mono
    intro X hX hE
    exact (not_le_of_gt hX)
      (original_p2_scaled_prefix_count W hG (classicalP2SpectrumReadout W hG Reg) hGen hN hs X r M (t g) ht.1 ht.2 (hg hs X hE))
  apply tendsto_order.mpr
  refine ⟨fun x hx => (not_lt_of_ge (bot_le : 0 ≤ x) hx).elim,?_⟩
  intro x hx
  filter_upwards [hBound,hErrors.eventually_lt_const hx] with g hB hE
  exact hB.trans_lt hE

end WP.V5.DenseGeometry

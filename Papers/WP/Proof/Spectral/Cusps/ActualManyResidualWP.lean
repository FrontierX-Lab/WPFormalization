import Papers.WP.Proof.Spectral.Cusps.ActualResidualPantsSourceCount
import Papers.WP.Proof.Spectral.Cusps.ActualResidualPantsProbability
import Papers.WP.Proof.Spectral.CriticalMatching.CuspidalDomination
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters
import Papers.WP.Proof.Probability.CompactVaguePairingMeasurable

/-! Original WP probabilities for the actual strict residual window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

universe u v w z

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.External WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.PreassignedCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.ShortCurves WP.V5.Stage1.CriticalMatching WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}

/-- The physical cutoff is positive and within the common short collar
regime across the full spectral interval in Theorem 14.7. -/
theorem residual_lengthThreshold_positive_and_collar
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4) :
    0 < residualLengthThreshold e ∧ residualLengthThreshold e < 2 * Real.arsinh 1 := by
  have hC : 0 ≤ residualAnchorConstant := by unfold residualAnchorConstant; positivity
  have hPos : 0 < 24 * (1 + residualAnchorConstant * e) := by positivity
  have hL : residualLengthThreshold e < 1/48 := by
    apply (div_lt_iff₀ hPos).mpr
    nlinarith [mul_nonneg hC he.le]
  have hS : (1:ℝ) ≤ Real.sqrt (1 + 1^2) := Real.le_sqrt_of_sq_le (by norm_num)
  have hA : Real.log 2 ≤ Real.arsinh 1 := by
    unfold Real.arsinh
    exact Real.log_le_log (by norm_num) (by linarith)
  exact ⟨div_pos he hPos,hL.trans (by linarith [Real.log_two_gt_d9])⟩

section
variable {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W)

/-- The exact strict residual multiplicity on the actual WP quotient.
Unstable indices are filled by zero for the sequential statement. -/
def sourceResidualPantsCount (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (e : ℝ) : ℝ :=
  if hs : WP.Stable g n then
    (residualPantsCount (sourceLift W g n hs X).group
      ((literalCuspData W hG).atlas g n hs X) (hG g n hs X) e).toReal
  else 0

/-- The ordinary orthogonal splitting on the actual WP surface is needed
only at strictly positive subquarter energies. -/
def SourcePositiveEigenspaceSplit : Prop :=
  ∀ g n (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)),
    ∀ lam ∈ Ioo (0 : ℝ) (1 / 4),
      let D := (literalCuspData W hG).atlas g n hs X
      let G₀ := (sourceLift W g n hs X).group
      PartialSpectral.eigenspace (ActualOperator.laplacian G₀ (hG g n hs X)) lam =
        Cusps.cuspidalEigenspace D (hG g n hs X) lam ⊔
          Cusps.residualEigenspace D (hG g n hs X) lam

end

variable (T : MulticurveTopology.{u, v, w, z} G H)
  (RG : MulticurveRestrictionGeometry G H T) (C : CollarGeometry G H T)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hG)

local instance residualLowEnergyLocallyCompact : LocallyCompactSpace ActualOperator.LowEnergy :=
  isLocallyClosed_Ico.locallyCompactSpace

include R in
/-- The literal strict residual count is Borel on the same WP moduli
space, by evaluation of the ordinary actual residual point measure. -/
theorem measurable_sourceResidualPantsCount (g n : ℕ) (e : ℝ) :
    Measurable (fun X => sourceResidualPantsCount W hG g n X e) := by
  by_cases hs : WP.Stable g n
  · have hK : MeasurableSet {p : ActualOperator.LowEnergy | p.val < e} :=
      measurableSet_lt measurable_subtype_coe measurable_const
    have h := ((WP.Probability.pointMeasure_borel_eval_measurable hK).ennreal_toReal).comp
      (R.residualMeasurable g n hs)
    change Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      (residualPantsCount (sourceLift W g n hs X).group
        ((literalCuspData W hG).atlas g n hs X) (hG g n hs X) e).toReal) at h
    simpa only [sourceResidualPantsCount,dite_eq_left hs] using h
  · simp only [sourceResidualPantsCount,dite_eq_right hs]
    exact measurable_const


variable (hSplit : SourcePositiveEigenspaceSplit W hG)

include RG C Cuts hSplit in
theorem original_planar_pants_count_le_source_residual
    {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4) :
    ((planarCuspCount T X 2 (residualLengthThreshold e) - 1 : ℕ) : ℝ) ≤
      sourceResidualPantsCount W hG g n X e := by
  let Δ := (sourceLift W g n hs X).group
  let D := (literalCuspData W hG).atlas g n hs X
  let l := sourceLift W g n hs X
  have hBase := original_short_pants_count_le_actual_residual T RG C AC Cuts X l
    e he heq (residual_lengthThreshold_positive_and_collar e he heq).2
    D (hG g n hs X) (hSplit g n hs X)
  have hFin : residualPantsCount Δ D (hG g n hs X) e < ⊤ := by
    unfold residualPantsCount
    refine ((residualLowMeasure_le_total Δ D (hG g n hs X)) _).trans_lt ?_
    exact (measure_mono (show {x : ActualOperator.LowEnergy | x.val < e} ⊆
      {x : ActualOperator.LowEnergy | x.val ≤ e} from
        fun x hx => (show x.val < e from hx).le)).trans_lt
      (actualLowMeasure_window_lt_top Δ (hG g n hs X) e)
  rw [sourceResidualPantsCount,dite_eq_left hs]
  simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono hFin.ne hBase

include RG C Cuts hSplit in
/-- The original actual WP statement (14.17), keeping the original
q-g scale and the strict residual spectral window. -/
theorem wp_many_small_residual_original_growing_genus
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | WP.pantsScale g (n g) * residualLengthThreshold e ^ 2 / 4 ≤
        sourceResidualPantsCount W hG g (n g) X e}) atTop (𝓝 1) := by
  let L := residualLengthThreshold e
  have hL := residual_lengthThreshold_positive_and_collar e he heq
  have hKnown := fixed_pants_minus_one_probability P G H T C MI n hn L hL.1 hL.2
  have hProb := WP.Spectral.wpProbability_eventually_probability P G n
    ((WP.Spectral.fast_cusps_eventually_two n hn).mono fun _ h => by omega)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hKnown tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℕ),hProb] with g hg hP
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hP
    have hgStable : WP.Stable g (n g) := by unfold WP.Stable; omega
    apply measureReal_mono _ (by finiteness)
    intro X hX
    change WP.pantsScale g (n g) * L ^ 2 / 4 ≤ ((H.pantsCount X L - 1 : ℕ) : ℝ) at hX
    rw [← original_planar_pants_count_eq_positive_genus T (by omega) X L] at hX
    exact hX.trans (original_planar_pants_count_le_source_residual T RG C AC Cuts W hG hSplit
      hgStable X e he heq)
  · filter_upwards [hProb] with g hP
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hP
    simpa only [probReal_univ] using (measureReal_mono (subset_univ _) (by finiteness :
      wpProbability G g (n g) univ ≠ ⊤) : (wpProbability G g (n g)).real _ ≤ _)

end WP.V5.Spectral.ShortPantsResidual

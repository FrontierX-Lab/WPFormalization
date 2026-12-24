import Papers.WP.Proof.Spectral.Dense.CuspPenalty.SourceCuspZeroProbability
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumLimit
import Papers.WP.Proof.Probability.PointMeasureAtoms
import Papers.WP.Proof.Probability.PointMeasureCountReconstruction
import Papers.WP.Proof.Probability.PointMeasureTopology
import Papers.WP.Proof.Probability.PointMeasurePrefixLawTransfer
import Papers.WP.Proof.Probability.Laplace.PointMeasureConvergence
import Papers.WP.Proof.Spectral.CriticalMatching.CuspidalDomination

/-! The residual point measure of Corollary 18.4, obtained by pushing the
literal residual multiplicities forward by the original A_g normalization. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Classical ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking WP.Probability
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.CriticalMatching
open WP.V5.DenseShifts WP.V5.DenseCapCount
universe u v w z

variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

private theorem pointMeasure_count_finite (ξ : PointMeasure E) (hξ : ξ.toMeasure univ < ∞)
    {S : Set E} (hS : MeasurableSet S) : ∃ n : ℕ, ξ.toMeasure S = n := by
  have hfin : ξ.toMeasure.support.Finite := by
    simpa only [univ_inter] using pointMeasure_finite_atoms_of_measure_lt_top ξ hξ
  let B := S ∩ ξ.toMeasure.support
  have hB : B.Finite := hfin.subset inter_subset_right
  have hBmeas : MeasurableSet B := hS.inter Measure.isClosed_support.measurableSet
  obtain ⟨n,h⟩ := ξ.integerOnRelCompact B hBmeas (by
    rw [hB.isClosed.closure_eq]
    exact hB.isCompact)
  refine ⟨n,le_antisymm ?_ (h ▸ measure_mono inter_subset_left)⟩
  have hmono : S ⊆ B ∪ ξ.toMeasure.supportᶜ := by
    intro x hx
    by_cases hmem : x ∈ ξ.toMeasure.support
    · exact Or.inl ⟨hx,hmem⟩
    · exact Or.inr hmem
  calc
    ξ.toMeasure S ≤ ξ.toMeasure (B ∪ ξ.toMeasure.supportᶜ) := measure_mono hmono
    _ ≤ ξ.toMeasure B + ξ.toMeasure ξ.toMeasure.supportᶜ := measure_union_le _ _
    _ = n := by rw [h, Measure.measure_compl_support, add_zero]

private def pointMeasure_push_finite (ξ : PointMeasure E) (hξ : ξ.toMeasure univ < ∞)
    (f : E → ℝ≥0) (hf : Measurable f) : PointMeasure ℝ≥0 := by
  letI : IsFiniteMeasure ξ.toMeasure := ⟨hξ⟩
  letI := Measure.isFiniteMeasure_map ξ.toMeasure f
  refine ⟨ξ.toMeasure.map f,inferInstance,inferInstance,?_⟩
  intro S hS _
  rw [Measure.map_apply hf hS]
  exact pointMeasure_count_finite ξ hξ (hf hS)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {B : SourceBundle A hcA} (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hG)

private def sourceARescale (g n : ℕ) : ActualOperator.LowEnergy → ℝ≥0 :=
  scaleEnergy (supercriticalScale P g n) (supercriticalScale_nonnegative P g n)

private theorem source_a_rescale_measurable (g n : ℕ) :
    Measurable (sourceARescale (P := P) g n) :=
  (measurable_const.mul measurable_subtype_coe).subtype_mk

private def sourceResidualUnscaled {g n : ℕ} (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) : PointMeasure ActualOperator.LowEnergy :=
  packageMeasure _ (Cusps.residualLowMeasure (Γ := (sourceLift W g n hs X).group)
    ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X)) (R.residualCounting g n hs X)

private theorem source_residual_unscaled_finite {g n : ℕ} (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) : (sourceResidualUnscaled W hG R hs X).toMeasure univ < ∞ := by
  let ξ := actualScaledPoint (literalFamily W hG g n hs) P g n (R.scaledCounting g n hs) X
  let M : ℝ≥0 := ⟨supercriticalScale P g n / 4,by
    exact div_nonneg (supercriticalScale_nonnegative P g n) (by norm_num)⟩
  have hp : (sourceARescale (P := P) g n) ⁻¹' Iic M = univ := by
    apply eq_univ_of_forall
    intro x
    change supercriticalScale P g n * x.val ≤ supercriticalScale P g n / 4
    calc
      _ ≤ supercriticalScale P g n * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left x.property.2.le (supercriticalScale_nonnegative P g n)
      _ = _ := by ring
  have hwhole : (actualLowVariable (literalFamily W hG g n hs) X) univ = ξ.toMeasure (Iic M) := by
    change _ = ((actualLowVariable (literalFamily W hG g n hs) X).map
      (sourceARescale (P := P) g n)) (Iic M)
    rw [Measure.map_apply (source_a_rescale_measurable g n) measurableSet_Iic,hp]
  have hle : (sourceResidualUnscaled W hG R hs X).toMeasure univ ≤
      (actualLowVariable (literalFamily W hG g n hs) X) univ := by
    change _ ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hG g n hs X) univ
    exact residualLowMeasure_le_total _ _ (hG g n hs X) univ
  rw [hwhole] at hle
  have hCompact : IsCompact (Iic M) := by
    simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := M))
  exact hle.trans_lt hCompact.measure_lt_top

/-- The exact residual low spectrum with multiplicities, including the
original zero convention on [0,∞). The unstable prefix is immaterial. -/
def sourceResidualMicroscopicPoint (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) :
    PointMeasure ℝ≥0 :=
  let _ : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  if hs : Stable g n then
    pointMeasure_push_finite (sourceResidualUnscaled W hG R hs X)
      (source_residual_unscaled_finite W hG R hs X) (sourceARescale (P := P) g n)
      (source_a_rescale_measurable g n)
  else emptyPointMeasure

theorem source_residual_microscopic_point_measurable (g n : ℕ) :
    Measurable (sourceResidualMicroscopicPoint W hG R g n) := by
  let _ : SecondCountableTopology (PointMeasure ℝ≥0) :=
    (pointMeasure_vague_metrizable_secondCountable ℝ≥0).2
  let _ : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  by_cases hs : Stable g n
  · apply CountReconstruction.pointMeasure_measurable_of_integrals
    intro f
    have he (X : G.Moduli g n (fun _ => 0)) :
        (∫ x, f x ∂(sourceResidualMicroscopicPoint W hG R g n X).toMeasure) =
          ∫ x, f (sourceARescale (P := P) g n x) ∂(sourceResidualUnscaled W hG R hs X).toMeasure := by
      unfold sourceResidualMicroscopicPoint
      rw [dite_eq_left hs]
      exact integral_map (source_a_rescale_measurable g n).aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    simp only [he]
    exact (pointMeasure_integral_measurable
      (f.continuous.measurable.comp (source_a_rescale_measurable g n))).comp (R.residualMeasurable g n hs)
  · have he : sourceResidualMicroscopicPoint W hG R g n = fun _ => emptyPointMeasure := by
      funext X
      rw [sourceResidualMicroscopicPoint, dite_eq_right hs]
    rw [he]
    exact measurable_const


/-- The original positive cusp multiplicity in the closed microscopic
prefix of the same source spectral measure. -/
def sourceMicroscopicCuspidalPrefix (g n : ℕ) (L : ℝ≥0)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  if hs : Stable g n then
    Cusps.cuspidalLowMeasure (Γ := (sourceLift W g n hs X).group)
      ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X)
      ((sourceARescale (P := P) g n) ⁻¹' Iic L)
  else 0

include R in
private theorem source_microscopic_cuspidal_prefix_measurable (g n : ℕ) (L : ℝ≥0) :
    Measurable (sourceMicroscopicCuspidalPrefix W hG g n L) := by
  let _ : LocallyCompactSpace ActualOperator.LowEnergy := isLocallyClosed_Ico.locallyCompactSpace
  by_cases hs : Stable g n
  · have he : sourceMicroscopicCuspidalPrefix W hG g n L = fun X =>
        (packageMeasure ActualOperator.LowEnergy
          (Cusps.cuspidalLowMeasure (Γ := (sourceLift W g n hs X).group)
            ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X))
          (R.cuspidalCounting g n hs X)).toMeasure ((sourceARescale (P := P) g n) ⁻¹' Iic L) := by
      funext X
      rw [sourceMicroscopicCuspidalPrefix, dite_eq_left hs]
      rfl
    rw [he]
    exact (pointMeasure_borel_eval_measurable
      (source_a_rescale_measurable g n measurableSet_Iic)).comp (R.cuspidalMeasurable g n hs)
  · have he : sourceMicroscopicCuspidalPrefix W hG g n L = fun _ => 0 := by
      funext X
      rw [sourceMicroscopicCuspidalPrefix, dite_eq_right hs]
    rw [he]
    exact measurable_const

private theorem source_microscopic_cuspidal_prefix_zero_iff {g n : ℕ} (hs : Stable g n)
    (L : ℝ≥0) (hA : 0 < supercriticalScale P g n)
    (hQuarter : (L : ℝ) / supercriticalScale P g n < 1 / 4)
    (X : G.Moduli g n (fun _ => 0)) :
    sourceMicroscopicCuspidalPrefix W hG g n L X = 0 ↔
      X ∉ sourceMicroscopicCuspidalEvent W hG g n L := by
  rw [sourceMicroscopicCuspidalPrefix, dite_eq_left hs]
  have he : (sourceARescale (P := P) g n) ⁻¹' Iic L =
      {e : ActualOperator.LowEnergy | e.val ≤ (L : ℝ) / supercriticalScale P g n} := by
    ext e
    change supercriticalScale P g n * e.val ≤ (L : ℝ) ↔ e.val ≤ (L : ℝ) / supercriticalScale P g n
    rw [le_div_iff₀ hA, mul_comm]
  rw [he]
  let J := (sourceLift W g n hs X).group
  let C : Cusps.CuspAtlas J := ((W.typeData g n hs).sourceCusps X).atlas
  let h := hG g n hs X
  refine (cuspidal_window_zero_iff J C h ((L : ℝ) / supercriticalScale P g n)).trans ?_
  constructor
  · intro hZero hEvent
    obtain ⟨hs', lam, hlam, hLt, u, hne, hu⟩ := hEvent
    let e : ActualOperator.LowEnergy := ⟨lam, hlam.le, hLt.trans_lt hQuarter⟩
    have hz := hZero e hlam hLt
    have hu' : u ∈ Cusps.cuspidalEigenspace C h e.val := hu
    rw [hz, Submodule.mem_bot] at hu'
    exact hne hu'
  · intro hNo e he0 heL
    refine le_antisymm (fun u hu => ?_) bot_le
    rw [Submodule.mem_bot]
    by_contra hne
    exact hNo ⟨hs, e.val, he0, heL, u, hne, hu⟩

/-- The original mode event is exactly nonzero cuspidal multiplicity in its
closed spectral prefix whenever the prefix ends below the quarter. -/
theorem source_microscopic_cuspidal_event_eq_prefix {g n : ℕ} (L : ℝ≥0)
    (hA : 0 < supercriticalScale P g n)
    (hQuarter : (L : ℝ) / supercriticalScale P g n < 1 / 4) :
    sourceMicroscopicCuspidalEvent W hG g n L =
      {X | sourceMicroscopicCuspidalPrefix W hG g n L X ≠ 0} := by
  ext X
  change (X ∈ sourceMicroscopicCuspidalEvent W hG g n L) ↔
    sourceMicroscopicCuspidalPrefix W hG g n L X ≠ 0
  by_cases hs : Stable g n
  · simpa only [not_not] using
      (not_congr (source_microscopic_cuspidal_prefix_zero_iff W hG hs L hA hQuarter X)).symm
  · rw [sourceMicroscopicCuspidalPrefix, dite_eq_right hs]
    constructor
    · rintro ⟨h, _⟩
      exact (hs h).elim
    · exact fun h => (h rfl).elim

include R in
/-- The exact microscopic cuspidal event is Borel on the original WP family. -/
theorem source_microscopic_cuspidal_event_measurable {g n : ℕ} (L : ℝ≥0)
    (hA : 0 < supercriticalScale P g n)
    (hQuarter : (L : ℝ) / supercriticalScale P g n < 1 / 4) :
    MeasurableSet (sourceMicroscopicCuspidalEvent W hG g n L) := by
  rw [source_microscopic_cuspidal_event_eq_prefix W hG L hA hQuarter]
  exact ((measurableSet_singleton (0 : ℝ≥0∞)).preimage
    (source_microscopic_cuspidal_prefix_measurable W hG R g n L)).compl

private theorem source_residual_microscopic_prefix_eq {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (hs : Stable g n) (L : ℝ≥0) (X : G.Moduli g n (fun _ => 0))
    (hX : sourceMicroscopicCuspidalPrefix W hG g n L X = 0) :
    (sourceResidualMicroscopicPoint W hG R g n X).toMeasure.restrict (Iic L) =
      (sourceDenseSpectrumPointAg W hG R g n X).toMeasure.restrict (Iic L) := by
  rw [sourceMicroscopicCuspidalPrefix, dite_eq_left hs] at hX
  let f := sourceARescale (P := P) g n
  have hf := source_a_rescale_measurable (P := P) g n
  let J := (sourceLift W g n hs X).group
  let C : Cusps.CuspAtlas J := ((W.typeData g n hs).sourceCusps X).atlas
  let _ : DiscreteTopology J := sourceLift_discrete W g n hs X
  let _ : IsCancelSMul J ℍ := sourceLift_free W g n hs X
  let h := hG g n hs X
  rw [sourceDenseSpectrumPointAg_eq_source W hG R g n hg hn X hs,
    sourceResidualMicroscopicPoint, dite_eq_left hs]
  change ((Cusps.residualLowMeasure (Γ := J) C h).map f).restrict (Iic L) =
    ((ActualOperator.lowEnergyMeasure J h).map f).restrict (Iic L)
  have hzero : ((Cusps.cuspidalLowMeasure (Γ := J) C h).map f).restrict (Iic L) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [Measure.map_apply hf measurableSet_Iic]
    exact hX
  have hsplit : ActualOperator.lowEnergyMeasure J h =
      Cusps.residualLowMeasure (Γ := J) C h + Cusps.cuspidalLowMeasure (Γ := J) C h :=
    (R.splitIdentification g n hs X).2.2.2
  rw [hsplit,Measure.map_add _ _ hf,
    Measure.restrict_add,hzero,add_zero]

/-- The third clause of Corollary 18.4 follows from the original total
spectrum law of Theorem 18.3 and the vanishing actual cusp window. The
source and the limiting point process keep their exact normalization. -/
theorem lawConverges_source_residual_microscopic_of_total
    (n : ℕ → ℕ) (hn : DenseGrowth n) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hExclude : ∀ L : ℝ, 0 < L → Tendsto
      (fun g => wpProbability G g (n g) (sourceMicroscopicCuspidalEvent W hG g (n g) L))
      atTop (𝓝 0))
    (hTotal : LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPointAg W hG R g (n g)) Q id) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceResidualMicroscopicPoint W hG R g (n g)) Q id := by
  let Bad := fun (L : ℝ≥0) (g : ℕ) => sourceMicroscopicCuspidalEvent W hG g (n g) L
  have hg : ∀ᶠ g : ℕ in atTop, 1 ≤ g := eventually_ge_atTop 1
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hS := (actual_cusp_zero_microscopic_scale P n hn).1
  have hA : Tendsto (fun g => supercriticalScale P g (n g)) atTop atTop := by
    have h := (actual_scale_quotient_tendsto P n hn₂).pos_mul_atTop
      (by unfold physicalP; positivity) hS
    apply h.congr'
    filter_upwards [hS.eventually_gt_atTop 0] with g hPos
    exact div_mul_cancel₀ _ hPos.ne'
  have hQuarter (L : ℝ≥0) : ∀ᶠ g in atTop, (L : ℝ) / supercriticalScale P g (n g) < 1 / 4 :=
    (hA.const_div_atTop (L : ℝ)).eventually_lt_const (by norm_num)
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hY : ∀ᶠ g in atTop, AEMeasurable (sourceDenseSpectrumPointAg W hG R g (n g))
      (wpProbability G g (n g)) := by
    filter_upwards [hg, hn₂] with g hgg hng
    have hs : Stable g (n g) := by unfold Stable; omega
    have he := funext fun X => sourceDenseSpectrumPointAg_eq_source W hG R g (n g) hgg hng X hs
    rw [he]
    exact (R.scaledMeasurable g (n g) hs).aemeasurable
  apply lawConverges_of_prefix_eq_off_bad_events pointMeasureLaplaceConvergence_proved
    (fun g => wpProbability G g (n g))
    (fun g => sourceResidualMicroscopicPoint W hG R g (n g))
    (fun g => sourceDenseSpectrumPointAg W hG R g (n g)) (Q : Measure _) id hprob
    (Eventually.of_forall fun g => (source_residual_microscopic_point_measurable W hG R g (n g)).aemeasurable)
    hY aemeasurable_id Bad ?_ ?_ ?_ hTotal
  · intro L
    filter_upwards [hA.eventually_gt_atTop 0, hQuarter L] with g hAg hq
    exact source_microscopic_cuspidal_event_measurable W hG R L hAg hq
  · intro L
    filter_upwards [hg, hn₂, hA.eventually_gt_atTop 0, hQuarter L] with g hgg hng hAg hq
    intro X hX
    have hs : Stable g (n g) := by unfold Stable; omega
    have hnX : X ∉ sourceMicroscopicCuspidalEvent W hG g (n g) L := hX
    rw [source_microscopic_cuspidal_event_eq_prefix W hG L hAg hq] at hnX
    exact source_residual_microscopic_prefix_eq W hG R hgg hng hs L X (not_not.mp hnX)
  · intro L
    have he : Tendsto (fun g => wpProbability G g (n g) (Bad L g)) atTop (𝓝 0) := by
      by_cases hL : 0 < (L : ℝ)
      · exact hExclude L hL
      · have hL₀ : (L : ℝ) = 0 := le_antisymm (le_of_not_gt hL) L.property
        have hEmpty (g : ℕ) : Bad L g = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro X hX
          obtain ⟨_, lam, hlam, hLe, _⟩ := hX
          rw [hL₀, zero_div] at hLe
          exact (not_le_of_gt hlam) hLe
        simp only [hEmpty, measure_empty]
        exact tendsto_const_nhds
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he

end WP.V5.DenseGeometry

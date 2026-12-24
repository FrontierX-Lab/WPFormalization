import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.Empirical
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.FixedCarrierGHP
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.SourceMarginals

/-! Rerooting measured Brownian spheres at their true volume samples.
The multipointed input concerns only the original metric spaces with
finitely many volume marks, as in Le Gall [123, Theorem 8.1]. Their empirical
measures converge on each original compact carrier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Brownian.MeasuredReroot

open Set Filter MeasureTheory ProbabilityTheory WP.V5.MeasuredGeometry
open WP.V5.Brownian.TangentCoding
open scoped unitInterval ENNReal _root_.Topology

/-- Literal independent uniform contour times for the auxiliary samples. -/
def contourMarkLaw : Measure (ℕ → I) :=
  Measure.infinitePi (fun _ : ℕ => (volume : Measure I))

instance : IsProbabilityMeasure contourMarkLaw := by
  unfold contourMarkLaw
  infer_instance

def unitTimeProbability : ProbabilityMeasure I := ⟨volume,inferInstance⟩

theorem empirical_contour_time_law_tendsto :
    ∀ᵐ w ∂contourMarkLaw, Tendsto (empirical w) atTop (𝓝 unitTimeProbability) := by
  let ξ (i : ℕ) (w : ℕ → I) := w i
  have hI : iIndepFun ξ contourMarkLaw :=
    iIndepFun_infinitePi (P:=fun _ : ℕ => (volume : Measure I))
      (X:=fun _ t => t) (fun _ => measurable_id)
  exact empirical_tendsto_ae contourMarkLaw unitTimeProbability ξ
    (fun _ _ h => hI.indepFun h)
    (fun i => (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure I)) i).hasLaw)

def unitContourProjection (w : LifetimeLabelPaths) :
    I → FiniteCodeSpace 1 w.1 w.2 := finiteCodeProjection 1 w.1 w.2

theorem continuous_unitContourProjection (w : LifetimeLabelPaths) :
    Continuous (unitContourProjection w) :=
  continuous_finiteCodeProjection 1 w.1 w.2 w.2.continuous

/-- The auxiliary marks have exactly the natural area law after the
original continuous contour projection. -/
theorem unitContourProjection_area (w : LifetimeLabelPaths) :
    (unitTimeProbability.map (unitContourProjection w)).toMeasure =
      finiteCodeVolume 1 zero_le_one w.1 w.2 := by
  rw [ProbabilityMeasure.toMeasure_map,finiteCodeVolume,←unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map (continuous_realFiniteCodeProjection 1 zero_le_one w.1 w.2 w.2.continuous).measurable
      measurable_subtype_coe]
  congr 1
  funext t
  exact congrArg (finiteCodeProjection 1 w.1 w.2) (clampedFiniteTime_mem 1 zero_le_one t).symm

/-- The original contour quotient and root with a prescribed contour
probability, transported through the actual quotient map. -/
def contourProbabilityCarrier (p : LifetimeLabelPaths × I) (ν : ProbabilityMeasure I) :
    CompactPointedMeasured :=
  let _ : CompactSpace (FiniteCodeSpace 1 p.1.1 p.1.2) :=
    (finiteCodePointedMeasured 1 zero_le_one p.1.1 p.1.2 p.1.2.continuous).compact
  compactProbabilityCarrier (unitContourProjection p.1 p.2) (ν.map (unitContourProjection p.1))

/-- Same sphere with the original natural area and root at the specified
contour time. The distinguished source sphere is obtained at time zero. -/
def measuredUnitSphereAt (w : LifetimeLabelPaths) (t : I) : CompactGHP :=
  toCompactGHP (contourProbabilityCarrier (w,t) unitTimeProbability)

theorem measuredUnitSphereAt_zero (w : LifetimeLabelPaths) :
    measuredUnitSphereAt w 0 =
      toCompactGHP (finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous) := by
  apply Quot.sound
  refine ⟨IsometryEquiv.refl _,?_,?_⟩
  · change unitContourProjection w 0 = realFiniteCodeProjection 1 zero_le_one w.1 w.2 0
    exact congrArg (finiteCodeProjection 1 w.1 w.2)
      (clampedFiniteTime_mem 1 zero_le_one (0:I)).symm
  · change Measure.map id (unitTimeProbability.map (unitContourProjection w)).toMeasure =
      finiteCodeVolume 1 zero_le_one w.1 w.2
    rw [Measure.map_id,unitContourProjection_area]

/-- Keep the entire original compact metric space. Only its measure is
temporarily the empirical measure on the other marked volume points. -/
def empiricalUnitSphereAt (w : LifetimeLabelPaths) (t : I) (samples : ℕ → I) (n : ℕ) :
    CompactGHP :=
  toCompactGHP (contourProbabilityCarrier (w,t) (empirical samples n))

theorem empiricalUnitSphereAt_tendsto (w : LifetimeLabelPaths) (t : I) (samples : ℕ → I)
    (h : Tendsto (empirical samples) atTop (𝓝 unitTimeProbability)) :
    Tendsto (empiricalUnitSphereAt w t samples) atTop (𝓝 (measuredUnitSphereAt w t)) := by
  let _ : CompactSpace (FiniteCodeSpace 1 w.1 w.2) :=
    (finiteCodePointedMeasured 1 zero_le_one w.1 w.2 w.2.continuous).compact
  exact compact_probability_carrier_tendsto (unitContourProjection w t) _ _
    ((ProbabilityMeasure.continuous_map (continuous_unitContourProjection w)).continuousAt.tendsto.comp h)

/-- Measured rerooting follows from the finite multipointed invariances.
The premise hMarks is Le Gall's multipointed identity evaluated on the
whole original metric carrier with equal empirical weights on its other
marks. In the conclusion the measure is the actual continuous area
pushforward, and the independent new root is sampled from that measure. -/
theorem measured_brownian_reroot_of_multipointed_laws
    (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ]
    (hRoot : Measurable (fun w => measuredUnitSphereAt w 0))
    (hDraw : Measurable (fun w : LifetimeLabelPaths × I => measuredUnitSphereAt w.1 w.2)) :
    let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
    let A (n : ℕ) (w : (LifetimeLabelPaths × I) × (ℕ → I)) :=
      empiricalUnitSphereAt w.1.1 0 w.2 n
    let B (n : ℕ) (w : (LifetimeLabelPaths × I) × (ℕ → I)) :=
      empiricalUnitSphereAt w.1.1 w.1.2 w.2 n
    (∀ n, AEMeasurable (A n) P) → (∀ n, AEMeasurable (B n) P) →
    (∀ n, P.map (A n) = P.map (B n)) →
    μ.map (fun w => measuredUnitSphereAt w 0) =
      (μ.prod (volume : Measure I)).map (fun w : LifetimeLabelPaths × I => measuredUnitSphereAt w.1 w.2) := by
  intro P A B hA hB hMarks
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  let R (w : (LifetimeLabelPaths × I) × (ℕ → I)) := measuredUnitSphereAt w.1.1 0
  let D (w : (LifetimeLabelPaths × I) × (ℕ → I)) := measuredUnitSphereAt w.1.1 w.1.2
  have hRS : Measurable R := hRoot.comp measurable_fst.fst
  have hDS : Measurable D := hDraw.comp measurable_fst
  have hAE : ∀ᵐ w ∂P, Tendsto (empirical w.2) atTop (𝓝 unitTimeProbability) := by
    have hPres : MeasurePreserving Prod.snd P contourMarkLaw := measurePreserving_snd
    have hAux : ∀ᵐ w ∂P.map Prod.snd, Tendsto (empirical w) atTop (𝓝 unitTimeProbability) := by
      rw [hPres.map_eq]
      exact empirical_contour_time_law_tendsto
    exact ae_of_ae_map hPres.measurable.aemeasurable hAux
  have hTA : TendstoInDistribution A atTop R (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto hA hRS.aemeasurable
      (hAE.mono fun w hw => empiricalUnitSphereAt_tendsto w.1.1 0 w.2 hw)
  have hTB : TendstoInDistribution B atTop D (fun _ => P) P :=
    tendstoInDistribution_of_ae_tendsto hB hDS.aemeasurable
      (hAE.mono fun w hw => empiricalUnitSphereAt_tendsto w.1.1 w.1.2 w.2 hw)
  have hEq : P.map R = P.map D := by
    have hExact : (fun i => (⟨P.map (A i),inferInstance⟩ : ProbabilityMeasure CompactGHP)) =
        (fun i => (⟨P.map (B i),inferInstance⟩ : ProbabilityMeasure CompactGHP)) := by
      funext i
      exact Subtype.ext (hMarks i)
    have hT := hTA.tendsto
    change Tendsto (fun i => (⟨P.map (A i),_⟩ : ProbabilityMeasure CompactGHP)) atTop _ at hT
    rw [hExact] at hT
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hT hTB.tendsto)
  have hRmap : P.map R = μ.map (fun w => measuredUnitSphereAt w 0) := by
    change P.map (((fun w : LifetimeLabelPaths => measuredUnitSphereAt w 0) ∘
      (Prod.fst : LifetimeLabelPaths × I → LifetimeLabelPaths)) ∘ Prod.fst) = _
    rw [← Measure.map_map (hRoot.comp measurable_fst) measurable_fst,
      ← Measure.map_map hRoot measurable_fst]
    simp [P]
  have hDmap : P.map D =
      (μ.prod (volume : Measure I)).map (fun w : LifetimeLabelPaths × I => measuredUnitSphereAt w.1 w.2) := by
    change P.map ((fun w : LifetimeLabelPaths × I => measuredUnitSphereAt w.1 w.2) ∘ Prod.fst) = _
    rw [← Measure.map_map hDraw measurable_fst]
    simp [P]
  exact hRmap.symm.trans (hEq.trans hDmap)

end WP.V5.Brownian.MeasuredReroot

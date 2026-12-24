import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumTransfer
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapMarkLawTransfer
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningScoreLawTransfer
import Papers.WP.Proof.Probability.PointMeasureDilationConvergence
import Papers.WP.Proof.RandomGeometry.QuadraticLengthIntensity

/-! The Appendix Q.5 spectral law transfer from the original cap process.
The compact-mark count laws suffice because the original WP tails are controlled.
Both normalizations act on the same original spectral measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open WP.V5.Stage1.PruningRetainedStarComparison

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.DenseGeometry WP.V5.DenseCapCount
open WP.V5.DenseShifts WP.Spectral.RelativeGeodesic WP.V5.Stage1.PruningScoreLawTransfer
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

/-- The spectral part of Appendix Q.5 transfers the compact-mark cap Poisson
laws to the actual PS spectrum, with tail control on the same WP source. -/
theorem source_dense_spectral_poisson_transfer_from_compact_cap_laws_of_sharp_error_scale_of_readout
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W)
    (Ξ : ∀ g n, G.Moduli g n (fun _ => 0) → PointMeasure ℝ≥0)
    (hΞ : ∀ g n, 1 ≤ g → 2 ≤ n → ∀ (hs : WP.Stable g n)
      (X : G.Moduli g n (fun _ => 0)) (t : ℝ≥0),
      (Ξ g n X).toMeasure (Iic t) =
        ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
          {e | e.val ≤ (t : ℝ) / (physicalP * denseS P g n)})
    (hMeas : ∀ g n, Measurable (Ξ g n))
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hcompact : CompactMarkPrefixPoissonLaws H n) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => Ξ g (n g)) Q id := by
  have hsub := (q14_score_scale_and_subcubic_of_sharp_error_scale P n hn hw).2
  have hcap := original_cap_score_poisson_law_of_compact_prefixes H T MI n hn hsub hcompact Q hQ
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hX : ∀ᶠ g in atTop, AEMeasurable (Ξ g (n g))
      (wpProbability G g (n g)) :=
    Eventually.of_forall fun g =>
      (hMeas g (n g)).aemeasurable
  have hY : ∀ᶠ g in atTop, AEMeasurable (fun X => originalCapScorePoint H X univ)
      (wpProbability G g (n g)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    exact originalCapScorePoint_aemeasurable H hg hng univ _
  apply lawConverges_of_multiplicative_sandwich _ _ _ hprob hX hY
    quadraticLengthIntensity Q hQ hcap
  intro tmax ζ hζ₀ hζ₁
  obtain ⟨Bad, hBad, hlim, hcounts⟩ := source_dense_spectrum_count_sandwich_from_m1_of_sharp_error_scale_of_readout
    A T AC Cuts B W hGraph Ξ hΞ C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ tmax ζ hζ₀ hζ₁
  exact ⟨Bad, Eventually.of_forall hBad, hlim, hcounts⟩

/-- The original PS pointwise readout. -/
theorem source_dense_spectral_poisson_transfer_from_compact_cap_laws_of_sharp_error_scale
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ (17 / 2 : ℝ) /
      (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0))
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hcompact : CompactMarkPrefixPoissonLaws H n) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPoint W hGraph R g (n g)) Q id := by
  exact source_dense_spectral_poisson_transfer_from_compact_cap_laws_of_sharp_error_scale_of_readout
    A T AC Cuts B W hGraph (sourceDenseSpectrumPoint W hGraph R)
    (fun g n hg hn _ X t => sourceDenseSpectrumPoint_prefix_measure W hGraph R g n hg hn X t)
    (sourceDenseSpectrumPoint_measurable W hGraph R)
    C MI RG hm1 n hn hw C₀ C₁ c hC₀ hC₁ hc hcδ Q hQ hcompact

/-- The spectral part of Appendix Q.5 transfers the compact-mark cap Poisson
laws to the actual PS spectrum, with tail control on the same WP source. -/
theorem source_dense_spectral_poisson_transfer_from_compact_cap_laws
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    (C₀ C₁ c : ℝ) (hC₀ : 0 < C₀) (hC₁ : 8 ≤ C₁) (hc : 0 < c)
    (hcδ : 2 * Real.pi * c < 1) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q)
    (hcompact : CompactMarkPrefixPoissonLaws H n) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPoint W hGraph R g (n g)) Q id :=
  source_dense_spectral_poisson_transfer_from_compact_cap_laws_of_sharp_error_scale A T AC Cuts B W hGraph R C MI RG hm1 n hn
    (q14_sharp_error_scale_tendsto_zero_of_persistence P n hn hw)
    C₀ C₁ c hC₀ hC₁ hc hcδ Q hQ hcompact

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (R : SpectralClassicalRegularity W hGraph)

/-- The deterministic normalization from PS back to the equivalent A_g scale. -/
def denseSpectrumInverseScale (g n : ℕ) : PositiveScale :=
  if h : 1 ≤ g ∧ 2 ≤ n then
    let a := denseSpectrumScaleRatio (P := P) g n h.1 h.2
    ⟨a.val⁻¹, inv_pos.mpr a.property⟩
  else ⟨1, one_pos⟩

/-- The alternate normalization of the same source spectrum by A_g. -/
def sourceDenseSpectrumPointAg (g n : ℕ)
    (X : G.Moduli g n (fun _ => 0)) : PointMeasure ℝ≥0 :=
  pointMeasureDilation (denseSpectrumInverseScale (P := P) g n)
    (sourceDenseSpectrumPoint W hGraph R g n X)

theorem sourceDenseSpectrumPointAg_eq_source (g n : ℕ) (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) (hs : WP.Stable g n) :
    sourceDenseSpectrumPointAg W hGraph R g n X =
      actualScaledPoint (literalFamily W hGraph g n hs) P g n (R.scaledCounting g n hs) X := by
  unfold sourceDenseSpectrumPointAg denseSpectrumInverseScale sourceDenseSpectrumPoint
  rw [dite_eq_left ⟨hg, hn⟩, dite_eq_left ⟨hg, hn⟩]
  dsimp only
  let a := denseSpectrumScaleRatio (P := P) g n hg hn
  apply pointMeasure_ext_toMeasure
  rw [pointMeasureDilation_toMeasure, pointMeasureDilation_toMeasure]
  rw [Measure.map_map
    (show Measurable (fun x : ℝ≥0 => a.val⁻¹ * x) from measurable_const.mul measurable_id)
    (show Measurable (fun x : ℝ≥0 => a.val * x) from measurable_const.mul measurable_id)]
  have hid : (fun x : ℝ≥0 => a.val⁻¹ * x) ∘ (fun x : ℝ≥0 => a.val * x) = id := by
    funext x
    simp only [Function.comp_apply, id_eq, ← mul_assoc, inv_mul_cancel₀ a.property.ne', one_mul]
  rw [hid, Measure.map_id]

/-- Deterministic rescaling of any exact PS readout by the original inverse scale. -/
theorem lawConverges_dense_spectrum_inverse_scale
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (Y : ∀ g, G.Moduli g (n g) (fun _ => 0) → PointMeasure ℝ≥0)
    (hY : ∀ g, Measurable (Y g)) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hPS : LawConverges (fun g => wpProbability G g (n g)) Y Q id) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g X => pointMeasureDilation (denseSpectrumInverseScale (P := P) g (n g))
        (Y g X)) Q id := by
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  apply lawConverges_pointMeasureDilation _ Y
    (fun g _ => denseSpectrumInverseScale (P := P) g (n g)) Q id hprob
    (Eventually.of_forall (fun g => (hY g).aemeasurable))
    (Eventually.of_forall fun _ => aemeasurable_const) aemeasurable_id hPS
  have hP : 0 < physicalP := by unfold physicalP; positivity
  have hs := (actual_scale_quotient_tendsto P n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 2)).div_const physicalP
  rw [div_self hP.ne'] at hs
  have hscale : Tendsto (fun g : ℕ =>
      ((denseSpectrumInverseScale (P := P) g (n g)).val : ℝ)) atTop (𝓝 1) := by
    apply hs.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ),
        (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hn'
    have hS := (dense_parameters_positive P g (n g) hg hn').2.2.2.2
    have hA : 0 ≤ supercriticalScale P g (n g) :=
      supercriticalScale_nonnegative P g (n g)
    rw [denseSpectrumInverseScale, dite_eq_left ⟨hg, hn'⟩]
    change supercriticalScale P g (n g) / denseS P g (n g) / physicalP =
      ((Real.toNNReal (physicalP * denseS P g (n g) / supercriticalScale P g (n g)) : ℝ≥0) : ℝ)⁻¹
    rw [Real.coe_toNNReal _ (div_nonneg (mul_pos hP hS).le hA), inv_div, div_div,
      mul_comm physicalP]
  intro δ hδ
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have habs := (hscale.sub hone).abs
  rw [sub_self, abs_zero] at habs
  apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)).congr'
  filter_upwards [habs.eventually_lt_const hδ] with g hg
  have he : {X : G.Moduli g (n g) (fun _ => 0) |
      δ ≤ |((denseSpectrumInverseScale (P := P) g (n g)).val : ℝ) - 1|} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun _ => not_le_of_gt hg)
  rw [he, measure_empty]

/-- Equivalent deterministic rescaling, on the same measured spectrum. -/
theorem lawConverges_sourceDenseSpectrumPointAg_of_PS
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hPS : LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPoint W hGraph R g (n g)) Q id) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun g => sourceDenseSpectrumPointAg W hGraph R g (n g)) Q id :=
  lawConverges_dense_spectrum_inverse_scale n hn
    (fun g => sourceDenseSpectrumPoint W hGraph R g (n g))
    (fun g => sourceDenseSpectrumPoint_measurable W hGraph R g (n g)) Q hPS

end WP.V5.Stage1.PruningCapScoreComparison

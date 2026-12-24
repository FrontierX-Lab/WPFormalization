import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.PrefixMarkExtension

/-! Actual WP source → native BC tree → uniform nonroot tip → literal prefix.
This closes the ordinary same-source law connection for the proved prefix RN.
Uniform vertex/area rerooting remains a distinct operation, not this tip mark. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.Geometry
open Common Common.Followup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.External.HyperbolicPacking

def attachUniformTip (t : FiniteTree) : Measure MarkedFiniteTree :=
  (uniformTip t.1).map (fun i => ⟨t.1, (t.2, i)⟩)

theorem measurable_attachUniformTip : Measurable attachUniformTip := by
  apply WP.V5.BC.measurable_sigma_sections
  intro s
  letI : IsProbabilityMeasure (uniformTip s) := by
    rw [← legacy_uniformTip]
    infer_instance
  apply Measure.measurable_of_measurable_coe
  intro A hA
  have hmk : Measurable (fun q : Coordinates s × Fin s.numLeaves =>
      (⟨s, q⟩ : MarkedFiniteTree)) := WP.V5.BC.measurable_sigma_inclusion s
  have hdom := hA.preimage hmk
  have hm := measurable_measure_prodMk_left (ν := uniformTip s) hdom
  convert hm using 1
  funext x
  change ((uniformTip s).map (fun i => (⟨s, (x,i)⟩ : MarkedFiniteTree))) A = _
  have hf : Measurable (fun i : Fin s.numLeaves => (⟨s, (x,i)⟩ : MarkedFiniteTree)) :=
    hmk.comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hf hA]
  rfl

theorem fixedSizeTreeMeasure_attachUniformTip (θ : ℝ) (N : ℕ) :
    (fixedSizeTreeMeasure θ N).bind attachUniformTip = fixedSizeMarkedTreeMeasure θ N := by
  rw [fixedSizeTreeMeasure, Measure.bind_smul _ _ measurable_attachUniformTip.aemeasurable,
    Measure.bind_sum _ _ measurable_attachUniformTip.aemeasurable,
    fixedSizeMarkedTreeMeasure]
  congr 1
  apply congrArg Measure.sum
  funext s
  split_ifs
  · letI : IsProbabilityMeasure (uniformTip s) := by
      rw [← legacy_uniformTip]
      infer_instance
    ext A hA
    have hi : Measurable (Sigma.mk s : Coordinates s → FiniteTree) :=
      WP.V5.BC.measurable_sigma_inclusion s
    have hmk : Measurable (fun q : Coordinates s × Fin s.numLeaves =>
        (⟨s, q⟩ : MarkedFiniteTree)) :=
      WP.V5.BC.measurable_sigma_inclusion s
    have hm : Measurable (fun t => attachUniformTip t A) :=
      (Measure.measurable_coe hA).comp measurable_attachUniformTip
    rw [Measure.bind_apply hA measurable_attachUniformTip.aemeasurable,
      lintegral_map hm hi, Measure.map_apply hmk hA, Measure.prod_apply (hmk hA)]
    apply lintegral_congr
    intro x
    exact Measure.map_apply (hmk.comp (measurable_const.prodMk measurable_id)) hA
  · simp

universe u v w
variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

def sourceMarkedTreeLaw {B : SourceBundle A hcomplete} {N : ℕ} {hs : WP.Stable 0 (N+2)}
    {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}
    (D : ClassicalFiniteWPDictionary B N hs W F) : Measure MarkedFiniteTree :=
  ((WP.External.wpProbability G 0 (N+2)).map (fun X => (D.encode X).1)).bind attachUniformTip

theorem sourceMarkedTreeLaw_eq {B : SourceBundle A hcomplete} {N : ℕ}
    {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
    {F : ClassicalFiniteGeometrySource} (D : ClassicalFiniteWPDictionary B N hs W F) :
    sourceMarkedTreeLaw D = fixedSizeMarkedTreeMeasure 0 N := by
  rw [sourceMarkedTreeLaw, D.normalized_tree_law, fixedSizeTreeMeasure_attachUniformTip]

/-- Full proved prefix RN on the actual same WP source, through the fixed
native encoding and actual uniform-tip kernel. No paper-new RN/normalizer
identity is a ClassicalFiniteWPDictionary field. -/
theorem source_full_prefix_RN {B : SourceBundle A hcomplete} {N : ℕ}
    {hs : WP.Stable 0 (N+2)} {W : ClassicalWPTypeSource B 0 (N+2) hs}
    {F : ClassicalFiniteGeometrySource} (D : ClassicalFiniteWPDictionary B N hs W F) (h : ℕ) :
    (sourceMarkedTreeLaw D).map (actualPrefixCode h) =
      ((prefixMeasure h 0).withDensity (prefixRNDensity 0 N h)).map Sum.inr +
        WP.V5.BC.finiteCemeteryMass 0 N h • Measure.dirac (Sum.inl ()) := by
  rw [sourceMarkedTreeLaw_eq]
  exact actual_full_prefix_RN ⟨0, ⟨le_rfl, Real.pi_pos⟩⟩ N h

end WP.V5.Brownian.BC.Geometry

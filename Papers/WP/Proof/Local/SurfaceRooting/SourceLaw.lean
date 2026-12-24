import Papers.WP.Proof.Local.SurfaceRooting.SurfaceLaw

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane ENNReal
namespace WP.V5.Local.SurfaceRooting
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Joint
open WP.External WP.External.HyperbolicPacking

/-- The original actual readModelFrame is Borel, not a new observable. -/
theorem measurable_readModelFrame (Gamma : SurfaceGroup) :
    Measurable (readModelFrame Gamma) := by
  have hm := measurable_fixed_coordinateSurface Gamma
  exact measurable_subtype_coe.comp hm

/-- True Borel dependence of the ORIGINAL rooted subgroup law; no original
SourceRootingMeasurability field remains unproved in this producer. -/
theorem measurable_rootedFrameLaw : Measurable rootedFrameLaw := by
  have hm := (Measure.measurable_map (fun G : SurfaceGroup => G.val) measurable_subtype_coe).comp
    measurable_surfaceFrameLaw
  simpa only [Function.comp_def,surfaceFrameLaw_map_val] using hm

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hcomplete : CompleteAmbient A}

theorem measurable_sourceCofinite (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) : Measurable (B.cofiniteGroup g n hs) := by
  apply Measurable.subtype_mk
  exact (B.measurableGroup g n hs).subtype_mk

theorem measurable_sourceSurfaceLaw (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => surfaceFrameLaw (B.cofiniteGroup g n hs X)) :=
  measurable_surfaceFrameLaw.comp (measurable_sourceCofinite B g n hs)

/-- BOTH old ordinary source-rooting fields are now actual conclusions from
the existing same-source measurableGroup. No FN-family field is inserted. -/
theorem sourceRootingMeasurability (B : SourceBundle A hcomplete) :
    SourceRootingMeasurability B where
  read g n hs X := measurable_readModelFrame (B.group g n hs X)
  family g n hs := measurable_rootedFrameLaw.comp (measurable_sourceCofinite B g n hs)

/-- First sample the ORIGINAL WP probability, then the SAME actual surface
rooted by its actual area/angle. The retained object is a SurfaceGroup,
not merely a finite configuration and not the unrooted groupLaw. -/
def surfaceRootedWPLaw (B : SourceBundle A hcomplete) (g n : ℕ) (hs : WP.Stable g n) :
    Measure SurfaceGroup :=
  (wpProbability G g n).bind (fun X => surfaceFrameLaw (B.cofiniteGroup g n hs X))

theorem surfaceRootedWPLaw_isProbability (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    IsProbabilityMeasure (surfaceRootedWPLaw B g n hs) := by
  let := wpProbability_isProbabilityMeasure G g n hs hpos
  constructor
  rw [surfaceRootedWPLaw,Measure.bind_apply MeasurableSet.univ
    (measurable_sourceSurfaceLaw B g n hs).aemeasurable]
  have hp : ∀ X : G.Moduli g n (fun _ => 0), surfaceFrameLaw (B.cofiniteGroup g n hs X) univ=1 := by
    intro X
    exact measure_univ
  simp only [hp,lintegral_const,measure_univ,mul_one]

/-- The original rootedGroupLaw normalization is proved using the now
constructed measurability producer, with no extra source-rooting premise. -/
theorem original_rootedGroupLaw_isProbability (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    IsProbabilityMeasure (B.rootedGroupLaw g n hs) :=
  B.rootedGroupLaw_isProbability (sourceRootingMeasurability B) g n hs hpos

/-- Forget only the subtype proof after the ORIGINAL WP bind: the result is
exactly the pre-existing rootedGroupLaw, without a replacement WP measure. -/
theorem surfaceRootedWPLaw_map_val (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) :
    (surfaceRootedWPLaw B g n hs).map (fun Gamma : SurfaceGroup => Gamma.val)=
      B.rootedGroupLaw g n hs := by
  apply Measure.ext
  intro s hmeas
  rw [Measure.map_apply measurable_subtype_coe hmeas,surfaceRootedWPLaw,
    Measure.bind_apply (hmeas.preimage measurable_subtype_coe)
      (measurable_sourceSurfaceLaw B g n hs).aemeasurable,
    SourceBundle.rootedGroupLaw,Measure.bind_apply hmeas
      ((sourceRootingMeasurability B).family g n hs).aemeasurable]
  apply lintegral_congr
  intro X
  have he := congrArg (fun mu : Measure SubgroupState => mu s)
    (surfaceFrameLaw_map_val (B.cofiniteGroup g n hs X))
  rw [Measure.map_apply measurable_subtype_coe hmeas] at he
  exact he

end WP.V5.Local.SurfaceRooting

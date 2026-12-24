import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.Actual
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.ClassicalRealization

/-! The SAME given original developing realization now realizes the actual
whole graft surface, area and recorded point. No existence or Borel choice,
no desired new law, and no resetting of root labels is assumed. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.RootForestGeometry
open Common VertexRoot P0RootProposal RootForestAddresses
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

theorem actual_root_representation_orbit_isometry (w : Spine 0) (d : RootInfiniteSeed)
    (hd : RootRepresents w d) (m : PatchRootMark d.1) (R : DevelopingRealization (.inr w)) :
    let := metricSpaceFromSpecification (actualGroup R.atlas R.holonomy) R.orbitGeometry
    ∃ G : GraftMetricRegularity (rootGraftedData d m),
    ∃ F : GraftedSurface (rootGraftedData d m) G ≃ᵢ OrbitSurface (actualGroup R.atlas R.holonomy),
      MeasurePreserving F (graftedArea (rootGraftedData d m) G)
        (WP.V5.Local.Representation.area (actualGroup R.atlas R.holonomy)) ∧
      F (graftedAreaRoot (rootGraftedData d m) G)=
        projection (actualGroup R.atlas R.holonomy)
          (R.atlas.chart (sourcePatchVertex w d hd m.1) • m.2.2.val) := by
  let := metricSpaceFromSpecification (actualGroup R.atlas R.holonomy) R.orbitGeometry
  obtain ⟨G,F,hMP,hRoot⟩ := actual_root_representation_isometry w d hd m R.regular
  have hInv : MeasurePreserving F.symm (graftedArea (rootGraftedData d m) G)
      (gluedArea (.inr w) R.regular.metric) := by
    refine ⟨F.symm.isometry.continuous.measurable,?_⟩
    rw [←hMP.map_eq,Measure.map_map F.symm.isometry.continuous.measurable hMP.measurable]
    have he : (F.symm ∘ F)=id := funext F.symm_apply_apply
    rw [he,Measure.map_id]
  refine ⟨G,F.symm.trans R.isometry,R.area_preserving.comp hInv,?_⟩
  change R.isometry (F.symm (graftedAreaRoot (rootGraftedData d m) G))=_
  rw [←hRoot,F.symm_apply_apply,sourceRecordedPoint,R.onPieces]

end WP.V5.Brownian.BC.RootForestGeometry

import Papers.WP.Proof.Local.CarrierPartition.Whole

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Local.CarrierIntegrability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.External.HyperbolicPacking

/-- The SAME actual complete source's frame mass is its ACTUAL area.
The native metric/area compatibility is proved from the given coherent
lift, not required as an unconstructed matching field. Angle mass is one,
in accordance with the project's fixed rotationAngleLaw normalization. -/
theorem source_frame_mass_eq (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (h : DeckRegularity S) (l : SL2Lift (sourceDeck S)) :
    frameMeasure (sourceGroup S h) univ=S.area univ := by
  rw [frameMeasure_univ]
  have ha := WP.V5.Stage1.NativeQuotient.sourceAreaCompatibility_of_lift S hc h l
  change MeasurePreserving (sourceIsometry S hc h _) S.area (area (sourceGroup S h)) at ha
  rw [←ha.map_eq,Measure.map_apply ha.measurable MeasurableSet.univ,Set.preimage_univ]

theorem source_frame_finite (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (h : DeckRegularity S) (l : SL2Lift (sourceDeck S)) :
    IsFiniteMeasure (frameMeasure (sourceGroup S h)) := by
  constructor
  rw [source_frame_mass_eq S hc h l]
  exact lt_top_iff_ne_top.mpr S.finite_area

end WP.V5.Local.CarrierIntegrability

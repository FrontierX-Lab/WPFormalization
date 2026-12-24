import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area
import Papers.WP.Proof.Geometry.CoherentSL.NativeArea
import Papers.WP.Proof.Local.Targets.MeasuredQuotients

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.NativeQuotient
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation

/-- The eight clauses hold on the original quotient metric and Dirichlet area
for every discrete torsion-free PSL group. -/
theorem quotientGeometrySpecification (Γ : SurfaceGroup) : QuotientGeometrySpecification Γ :=
  ⟨native_quotientDistance_symm Γ, native_quotientDistance_triangle Γ,
    native_quotientDistance_eq_zero Γ, native_isOpen_iff_quotientDistance Γ,
    measurable_dirichletDomain Γ, dirichletDomain_injOn Γ, native_dirichletDomain_image Γ,
    fun _ hs hi => native_area_image Γ hs hi⟩

/-- The specification on the same native group is compatible with any given lift. -/
theorem quotientGeometrySpecification_of_lift (Γ : SurfaceGroup) (_l : SL2Lift (Deck Γ)) :
    QuotientGeometrySpecification Γ := quotientGeometrySpecification Γ

private theorem compact_ambientClosedBall (Γ : SurfaceGroup) (r : ℝ) :
    IsCompact (ambientClosedBall Γ r) := by
  rw [native_ambientClosedBall_eq_image]
  exact (isCompact_closedBall UpperHalfPlane.I r).image (continuous_projection Γ)

/-- The fixed ambient closed balls are compact without a finite-area condition. -/
theorem isCompact_ambientClosedBall (Γ : SurfaceGroup) (_l : SL2Lift (Deck Γ)) (r : ℝ) :
    IsCompact (ambientClosedBall Γ r) := compact_ambientClosedBall Γ r

private theorem actualMetric_properSpace (Γ : SurfaceGroup) :
    let := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
    ProperSpace (OrbitSurface Γ) := by
  let := metricSpaceFromSpecification Γ (quotientGeometrySpecification Γ)
  refine ProperSpace.of_seq_closedBall (x := root Γ) (r := fun r : ℝ => r)
    Filter.tendsto_id ?_
  exact Filter.Eventually.of_forall fun r => by
    rw [native_closedBall_eq Γ (quotientGeometrySpecification Γ)]
    rw [WP.V5.Local.Statements.quotient_native_topology]
    exact compact_ambientClosedBall Γ r

/-- Properness of the installed native metric on the original topology. -/
theorem nativeMetric_properSpace (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    let := metricSpaceFromSpecification Γ (quotientGeometrySpecification_of_lift Γ l)
    ProperSpace (OrbitSurface Γ) := actualMetric_properSpace Γ

theorem nativeMetric_area_locallyFinite (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    let := metricSpaceFromSpecification Γ (quotientGeometrySpecification_of_lift Γ l)
    IsLocallyFiniteMeasure (area Γ) := native_area_locallyFinite Γ

/-- Ordinary geometry on the original native PSL quotient, with its fixed
metric formula and physical Dirichlet area. -/
theorem quotientClassicalGeometry : WP.V5.Local.Statements.QuotientClassicalGeometry where
  geometry := quotientGeometrySpecification
  proper := actualMetric_properSpace
  locallyFinite := native_area_locallyFinite

/-- Original-source area compatibility is now a conclusion on the same source,
with the native metric/area specification itself constructed, not assumed. -/
theorem sourceAreaCompatibility_of_lift
    (S : WP.External.HyperbolicPacking.QuotientSurface.{u}) (hc : S.domain = univ)
    (h : WP.V5.Local.Joint.DeckRegularity S)
    (l : SL2Lift (WP.V5.Local.Joint.sourceDeck S)) :
    WP.V5.Local.Joint.SourceAreaCompatibility S hc h
      (quotientGeometrySpecification_of_lift (WP.V5.Local.Joint.sourceGroup S h) l) :=
  WP.V5.Stage1.CoherentLift.sourceAreaCompatibility_of_lift S hc h
    (quotientGeometrySpecification_of_lift (WP.V5.Local.Joint.sourceGroup S h) l) l

end WP.V5.Stage1.NativeQuotient

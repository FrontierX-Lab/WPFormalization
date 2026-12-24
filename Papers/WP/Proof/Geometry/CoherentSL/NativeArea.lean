import Papers.WP.Proof.Geometry.CoherentSL.Area
import Papers.WP.Proof.Spectral.Joint.SourceLiftCompatibility

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation Set MeasureTheory
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel

/-- The old independent SourceAreaCompatibility obligation is discharged on
this SAME source and coherent lift, conditional only on the already fixed
native metric/Dirichlet specification. No area matching is an input. -/
theorem sourceAreaCompatibility_of_lift (S : QuotientSurface.{u}) (hc : S.domain=univ)
    (h : DeckRegularity S) (hΓ : QuotientGeometrySpecification (sourceGroup S h))
    (l : SL2Lift (sourceDeck S)) : SourceAreaCompatibility S hc h hΓ := by
  dsimp only [SourceAreaCompatibility]
  let := metricSpaceFromSpecification (sourceGroup S h) hΓ
  let := source_lift_discrete S l
  let := source_lift_free S l
  let E := sourceIsometry S hc l
  have hE : MeasurePreserving E (OrbitSurface.area l.group) S.area := sourceIsometry_area S hc l
  have hInv : MeasurePreserving E.symm S.area (OrbitSurface.area l.group) :=
    MeasurePreserving.symm E.toHomeomorph.toMeasurableEquiv hE
  have hMP := (WP.V5.Task2.CriticalMoving.Joint.liftForward_measurePreserving
    (sourceGroup S h) l hΓ).comp hInv
  have he : WP.V5.Task2.CriticalMoving.Joint.liftForward (sourceGroup S h) l ∘ E.symm =
      WP.V5.Local.Joint.sourceIsometry S hc h hΓ := by
    funext p
    obtain ⟨z,_,rfl⟩ := S.surjective_on_domain p
    have hEz : E.symm (S.project z)=OrbitSurface.projection l.group z := by
      apply E.injective
      rw [E.apply_symm_apply]
      rfl
    change WP.V5.Task2.CriticalMoving.Joint.liftForward (sourceGroup S h) l (E.symm (S.project z))=_
    rw [hEz]
    change WP.V5.Local.Representation.projection (sourceGroup S h) z =
      (quotientSourceEquiv S hc h).symm (S.project z)
    exact (sourceEquiv_projection S hc h z).symm
  rw [he] at hMP
  exact hMP

end WP.V5.Stage1.CoherentLift

import Papers.WP.Proof.Local.CoreMarking.Admissible
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Geometry.ActualFiniteCutCanonicalArea

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Stage1.FiniteCutPantsModel
open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Task2.CriticalMoving.Joint WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped UpperHalfPlane MatrixGroups

/-- FULL actual PSL/SL core area compatibility for a given coherent lift.
No finite total area of the COMPLETE subgroup cover is asserted. -/
theorem lifted_core_area_eq (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) :
    let _ := CoherentLift.lift_discrete (Deck Gamma) l
    let _ := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
    let _ := CoherentLift.lift_free (Deck Gamma) l
    convexCoreArea Gamma=OrbitSurface.area l.group
      (OrbitSurface.projection l.group '' CoreCover.coreDomain Gamma.val.group) := by
  dsimp only
  let _ := CoherentLift.lift_discrete (Deck Gamma) l
  let _ := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let _ := CoherentLift.lift_free (Deck Gamma) l
  let e := liftHomeomorph Gamma l
  have hMP : MeasurePreserving e (OrbitSurface.area l.group) (area Gamma) :=
    NativeQuotient.liftForward_measurePreserving Gamma l
  have himage : convexCoreRegion Gamma=e ''
      (OrbitSurface.projection l.group '' CoreCover.coreDomain Gamma.val.group) := by
    rw [image_image]
    rfl
  have he := hMP.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding (convexCoreRegion Gamma)
  have hpre : e ⁻¹' convexCoreRegion Gamma=
      OrbitSurface.projection l.group '' CoreCover.coreDomain Gamma.val.group := by
    rw [himage,preimage_image_eq _ e.injective]
  rw [hpre] at he
  exact he.symm

/-- An original finite cut supplies actual core interior and finite core
area internally, once its literal group/core realization is fixed. Neither
property is an extra model/trial/finiteness result field. -/
theorem finite_cut_core_normal_data (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (hf : OrbitSurface.area Delta univ≠⊤) (F : Finset (Classes.Primitive Delta))
    (z : ℍ) (hz : z∈FiniteCut.cutOpen Delta F)
    (hgroup : FiniteCut.pieceGroup Delta F z=l.group)
    (hdomain : FiniteCut.pieceDomain Delta F z=CoreCover.coreDomain Gamma.val.group) :
    (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty ∧ convexCoreArea Gamma≠⊤ := by
  let _ := CoherentLift.lift_discrete (Deck Gamma) l
  let _ := CoherentLift.native_free_of_torsionFree (Deck Gamma) Gamma.property.2
  let _ := CoherentLift.lift_free (Deck Gamma) l
  refine ⟨?_,?_⟩
  · rw [←hdomain]
    exact FiniteCut.pieceDomain_interior_nonempty Delta F z hz
  · rw [lifted_core_area_eq Gamma l,←hdomain]
    have hTransport (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
        (hEq : G=l.group)
        (hFinite : OrbitSurface.area G (OrbitSurface.projection G '' FiniteCut.pieceDomain Delta F z)≠⊤) :
        OrbitSurface.area l.group (OrbitSurface.projection l.group '' FiniteCut.pieceDomain Delta F z)≠⊤ := by
      subst G
      exact hFinite
    exact hTransport _ hgroup (FiniteCut.pieceDomain_finite_area Delta hf F z hz)

end WP.V5.Stage1.FiniteCutPantsModel

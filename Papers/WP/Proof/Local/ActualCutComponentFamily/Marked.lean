import Papers.WP.Proof.Local.ActualCutComponentFamily.Peripheral
import Papers.WP.Proof.Local.ActualCutComponentFamily.Boundary
import Papers.WP.Proof.Local.ActualCutComponentFamily.Relabel
import Papers.WP.Proof.Local.MarkedReference.Classical
import Papers.WP.Proof.Local.CoreMarking.Admissible

/-! Ordinary marking of the SAME actual finite-cut component, with produced
full core coordinates and exact original reference label order. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutComponentFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.CoreMarking WP.V5.Local.FN WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.ActualCutFibre WP.V5.CutCoreDictionary WP.V5.NativeCoordinates
open WP.V5.Stage1.CoherentLift
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain IntrinsicBoundary OriginalBD

/-- Full core finiteness follows from the produced ACTUAL area transport. -/
theorem core_finite_of_coordinates {S:QuotientSurface.{u}} {Gamma:SurfaceGroup}
    (C:CoreCoordinateRealization S Gamma) : convexCoreArea Gamma≠⊤ := by
  have h0:=congrArg (fun mu:Measure (OrbitSurface Gamma)=>mu univ) (coreArea_map Gamma C.core_measurable)
  have hcore:coreArea Gamma univ=convexCoreArea Gamma:=by
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,convexCoreArea] using h0
  have h1:=C.area_preserving.measure_preimage MeasurableSet.univ
  have ha:coreArea Gamma univ=S.area univ:=by simpa only [preimage_univ] using h1
  rw [←hcore,ha]
  exact S.finite_area

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance markedLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance markedLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (F:Finset (Classes.Primitive l.group))
  (hs:∀a∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group a).axis)
    (Ico 0 (Classes.length l.group a)))
  (hd:∀a∈F,∀b∈F,a≠b→Disjoint (Classes.trace l.group a) (Classes.trace l.group b))
  (z:ℍ) (hz:z∈cutOpen l.group F)
local instance markedComponentDiscrete : DiscreteTopology (componentLift B h l F z).group:=
  inferInstanceAs (DiscreteTopology (pieceGroup l.group F z))
local instance markedComponentFree : IsCancelSMul (componentLift B h l F z).group ℍ:=
  inferInstanceAs (IsCancelSMul (pieceGroup l.group F z) ℍ)

/-- The complete cusp catalogue and physical boundary catalogue are actual
constructed inputs to the OLD ordinary marking theorem, not result fields. -/
theorem exists_native_labelled_marked_point
    (beta:Fin (borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).cusps≃
      WP.Geometry.HyperbolicCusps.ParabolicCuspClass (pieceGroup l.group F z))
    {m:ℕ} (R:CofiniteSurfaceGroup) (P:PeripheralSystem R.val m)
    (pants:ReferencePants R P (geometricGenus l.group F z hz (source_lift_finite_area B.surface hc l) hs hd))
    (e:Fin ((borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).cusps+
      (borderedGeometry l.group F z hz (source_lift_finite_area B.surface hc l) hs hd).boundaries)≃Fin m)
    (L:Fin m→ℝ)
    (hL:L∘e=Fin.append (fun _=>0) (nativeBoundary B hc h l F hs hd z hz).lengths) :
    let Gamma:=cutSurface (sourceGroup B.surface h) l F z
    let Q:=nativePeripheral Gamma (componentLift B h l F z) beta
    let bd:=nativeBoundary B hc h l F hs hd z hz
    ∃(M:CoreMarking R Gamma (WP.V5.Local.CuspLabels.reindexPeripheral P e) Q bd)
      (rho:MarkedRepresentation P L)
      (_C:CoreCoordinateRealization
        (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz) (markedImage rho)),
      rho.val=M.representation ∧ markedImage rho=Gamma := by
  dsimp only
  let Gamma:=cutSurface (sourceGroup B.surface h) l F z
  let lH:=componentLift B h l F z
  let : DiscreteTopology lH.group:=inferInstanceAs (DiscreteTopology (pieceGroup l.group F z))
  let : IsCancelSMul lH.group ℍ:=inferInstanceAs (IsCancelSMul (pieceGroup l.group F z) ℍ)
  let Q:=nativePeripheral Gamma lH beta
  let bd:=nativeBoundary B hc h l F hs hd z hz
  let P':=WP.V5.Local.CuspLabels.reindexPeripheral P e
  let C0:=nativeCutCoreCoordinates B hc h l F hs hd z hz
  obtain ⟨M⟩:=WP.V5.Local.MarkedReference.Classical.fixed_reference_marking Gamma lH l.group
    (source_lift_finite_area B.surface hc l) F hs hd z hz rfl
    (native_core_eq B hc h l F hs hd z hz) Q bd R P' (reindexReferencePants P e pants) rfl
  have hi:(interior (CoreCover.coreDomain Gamma.val.group)).Nonempty:=by
    rw [←native_core_eq B hc h l F hs hd z hz]
    exact pieceDomain_interior_nonempty l.group F z hz
  have ha:=M.mixedAdmissible hi (core_finite_of_coordinates C0)
  have had:MixedAdmissible P' (L∘e) M.representation:=by rw [hL];exact ha
  let rho:MarkedRepresentation P L:=⟨M.representation,unindexMixedAdmissible P e L M.representation had⟩
  have himage:markedImage rho=Gamma:=M.represented_surface_eq
  have C:CoreCoordinateRealization
      (finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) F hs hd z hz)
      (markedImage rho):=by rw [himage];exact C0
  exact ⟨M,rho,C,rfl,himage⟩
end WP.V5.CutComponentFamily

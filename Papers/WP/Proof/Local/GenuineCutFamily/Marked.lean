import Papers.WP.Proof.Local.GenuineCutFamily.Relabel
import Papers.WP.Proof.Local.GenuineCutFamily.Coordinates

/-! Fresh marked point against the TARGET reference peripheral system.
The actual native and original coordinates have identity gauge, with the
same original cusp and complete formal-side systems. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.ReindexedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.CoreMarking WP.V5.CutCoreDictionary WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.NativeCoordinates
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FiniteCut.OriginalBD
open WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance markedRelabelDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance markedRelabelFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {k n:ℕ} (κ:Fin k→Classes.Primitive l.group) (hi:Function.Injective κ)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (beta:Fin n≃ParabolicCuspClass l.group)
local notation "D"=>cutData B hc l κ hi hs hd beta
variable (E:MulticurveCutData n k) (a:MulticurveCutData.Isomorphism (cutData B hc l κ hi hs hd beta) E)
  (c:Fin (cutData B hc l κ hi hs hd beta).components)

theorem exists_reindexed_marked_point (R:CofiniteSurfaceGroup)
    (P:PeripheralSystem R.val (E.boundaryCount (a.vertexEquiv c)))
    (pants:ReferencePants R P (E.genus (a.vertexEquiv c))) :
    let e:=componentSlots B hc l κ hi hs hd beta E a c
    let L:=E.boundaryLengths (sourceEdgeLengths B hc l κ) (a.vertexEquiv c)
    ∃(M:CoreMarking R (componentGroup B hc h l κ hi hs hd beta c)
        (WP.V5.Local.CuspLabels.reindexPeripheral P e)
        (componentCusps B hc h l κ hi hs hd beta c) (componentBoundaries B hc h l κ hi hs hd beta c))
      (rho:MarkedRepresentation P L)
      (C0:CoreCoordinateRealization (componentNativeSurface B hc l κ hi hs hd beta c) (markedImage rho))
      (C:CoreCoordinateRealization (pieceAt B hc l κ hi hs hd beta c).model.surface (markedImage rho)),
      rho.val=M.representation ∧ markedImage rho=componentGroup B hc h l κ hi hs hd beta c ∧
        C0.coordinate=1 ∧ C.coordinate=1:=by
  dsimp only
  let F:=MarkedCut.orderedCut l.group κ
  let hS:=MarkedCut.orderedCut_simple l.group κ hs
  let hD:=MarkedCut.orderedCut_disjoint l.group κ hd
  let v:=(MarkedCut.componentEquiv l.group κ hi hs hd (source_lift_finite_area B.surface hc l) beta).symm c
  let z:=GlobalFactory.lift l.group F v
  let hz:=GlobalFactory.lift_mem l.group F v
  let e:=componentSlots B hc l κ hi hs hd beta E a c
  let L:=E.boundaryLengths (sourceEdgeLengths B hc l κ) (a.vertexEquiv c)
  have hL:L∘e=Fin.append (fun _=>0) (nativeBoundary B hc h l F hS hD z hz).lengths:=by
    rw [componentSlots_lengths B hc l κ hi hs hd beta E a c]
    apply congrArg (Fin.append (fun _=>0))
    funext j
    exact (nativeBoundary_lengths B hc h l F hS hD z hz j).symm
  have pantsNative:ReferencePants R P (geometricGenus l.group F z hz
      (source_lift_finite_area B.surface hc l) hS hD):=by
    have hg:geometricGenus l.group F z hz (source_lift_finite_area B.surface hc l) hS hD=(D).genus c:=rfl
    rw [hg]
    simpa only [a.genus_eq c] using pants
  obtain ⟨M,rho,_C,hRho,hImage⟩:=exists_native_labelled_marked_point B hc h l F hS hD z hz
    (GlobalFactory.intrinsicCuspIndex l.group F hS hD (source_lift_finite_area B.surface hc l) v)
    R P pantsNative e L hL
  let baseC:=nativeCutCoreCoordinates B hc h l F hS hD z hz
  let C0:CoreCoordinateRealization (componentNativeSurface B hc l κ hi hs hd beta c) (markedImage rho):=
    hImage.symm ▸ baseC
  have hC0:C0.coordinate=1:=
    (transported_coordinate baseC hImage.symm).trans (native_coordinate_one B hc h l F hS hD z hz)
  let C:CoreCoordinateRealization (pieceAt B hc l κ hi hs hd beta c).model.surface (markedImage rho):=
    liftCoreCoordinates C0
  exact ⟨M,rho,C0,C,hRho,hImage,hC0,hC0⟩
/-- Exact physical-vector transport only. No action of a permutation on
G.Moduli or its measure is postulated. -/
theorem exists_reindexed_marked_point_at (R:CofiniteSurfaceGroup)
    (P:PeripheralSystem R.val (E.boundaryCount (a.vertexEquiv c)))
    (pants:ReferencePants R P (E.genus (a.vertexEquiv c)))
    (x:Fin k→ℝ) (hx:x=sourceEdgeLengths B hc l κ) :
    let e:=componentSlots B hc l κ hi hs hd beta E a c
    let L:=E.boundaryLengths x (a.vertexEquiv c)
    ∃(M:CoreMarking R (componentGroup B hc h l κ hi hs hd beta c)
        (WP.V5.Local.CuspLabels.reindexPeripheral P e)
        (componentCusps B hc h l κ hi hs hd beta c) (componentBoundaries B hc h l κ hi hs hd beta c))
      (rho:MarkedRepresentation P L)
      (C0:CoreCoordinateRealization (componentNativeSurface B hc l κ hi hs hd beta c) (markedImage rho))
      (C:CoreCoordinateRealization (pieceAt B hc l κ hi hs hd beta c).model.surface (markedImage rho)),
      rho.val=M.representation ∧ markedImage rho=componentGroup B hc h l κ hi hs hd beta c ∧
        C0.coordinate=1 ∧ C.coordinate=1:=by
  subst x
  exact exists_reindexed_marked_point B hc h l κ hi hs hd beta E a c R P pants
end WP.V5.ReindexedCut

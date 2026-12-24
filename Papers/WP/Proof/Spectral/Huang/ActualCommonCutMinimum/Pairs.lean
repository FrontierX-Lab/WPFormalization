import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.Actual
import Papers.WP.Proof.Local.DisjointCarriers.Incidences

/-! ANY two original carriers with disjoint interiors become TWO DISTINCT
actual children of their ONE literal union boundary cut. The actual AH
values at these common-cut children are proved to be the SAME preassigned
record values, for ALL signed tests and repetitions. No supplied value,
record compatibility, primitive bijection or WP result is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.AHCommonMinimum
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.DisjointCarriers
open WP.V5.NSSecond WP.V5.BoundedCodes WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance pairMinimumDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance pairMinimumFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)

/-- The preassigned record has exactly the original carrier's physical
image. The full actual code is used, not an equality of numeric tags. -/
theorem carrier_record_image (SP:SupportingPieceClassics B hc) (Y:CarrierImage B hc SP):
    recordImage B hc l beta (carrierRecord B hc l beta SP Y)=Y.val:=by
  let q:=carrierRecord B hc l beta SP Y
  have hr:=record_code_image B hc l q.catalogue q.simple q.disjoint beta q.root
  change codeImage B hc l (starRawCode B hc l beta q)=_ at hr
  exact hr.symm.trans ((congrArg (codeImage B hc l)
    (starRawCode_carrierRecord B hc l beta SP Y)).trans (codeImage_carrierCode B hc l beta SP Y))

variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (h:DeckRegularity B.surface)
include W0 h

/-- A genuine arbitrary common-cut child on the original carrier has the
SAME preassigned record's AH value. The finite ambient-minimum bijection
supplies the equality internally; no same-image isometry is assumed. -/
theorem actual_child_orbital_eq_preassigned_record {k:ℕ}
    (kappa:Fin k→Classes.Primitive l.group) (hi:Function.Injective kappa)
    (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
      (Ico 0 (Classes.length l.group (kappa i))))
    (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
    (c:Fin (cutData B hc l kappa hi hs hd beta).components)
    (SP:SupportingPieceClassics B hc) (Y:CarrierImage B hc SP)
    (hY:Y.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
      intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model)
    (f:ℝ→ℝ) (T:ℝ):
    (∑alpha∈((pieceAt B hc l kappa hi hs hd beta c).model.curves.short T).filter
      (FullFilling (pieceAt B hc l kappa hi hs hd beta c).model
        (pieceAt B hc l kappa hi hs hd beta c).boundary),
      primitiveWeight (pieceAt B hc l kappa hi hs hd beta c).model f T alpha)=
      recordWeight B hc l beta (carrierRecord B hc l beta SP Y) f T:=by
  let q:=carrierRecord B hc l beta SP Y
  have hI:=carrier_record_image B hc l beta SP Y
  exact pieceAt_orbital_eq_of_image B hc l beta kappa hi hs hd W0 h
    (nativeEdges B hc l q.catalogue) (nativeEdges_injective B hc l q.catalogue)
    (nativeEdges_simple B hc l q.catalogue q.simple)
    (nativeEdges_disjoint B hc l q.catalogue q.disjoint) c q.root
    (hY.symm.trans hI.symm) f T

/-- The original disjoint-carrier pair itself supplies a genuine SAME union
cut and ordered distinct roots, covering every edge. Their two actual AH
values equal the SAME original preassigned record product before ALL tests.
This is pointwise geometry/value matching, not a cardinal majorant or an
assumed ambient cutting law. -/
theorem disjoint_carrier_pair_actual_orbital_components
    (P Q:SupportingPieceClassics B hc) (Y:CarrierImage B hc P) (Z:CarrierImage B hc Q)
    (hYZ:Disjoint Y.val Z.val):
    let F:=boundaryCatalogue B (normalizedPiece B hc l P Y)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z)
    let kappa:=nativeEdges B hc l F
    let hi:=nativeEdges_injective B hc l F
    let hs:=nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l P Q Y Z)
    let hd:=nativeEdges_disjoint B hc l F (fun a ha b hb hab=>
      disjoint_carrier_union_catalogue_disjoint B hc l P Q Y Z hYZ a b ha hb hab)
    let D:=cutData B hc l kappa hi hs hd beta
    ∃c d:Fin D.components,c≠d ∧
      Y.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model ∧
      Z.val=(pieceAt B hc l kappa hi hs hd beta d).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta d).model ∧
      (∀e:Fin F.card,∃b:Fin 2,D.edgeVertex (e,b)=c ∨D.edgeVertex (e,b)=d) ∧
      ∀(f q:ℝ→ℝ)(T S:ℝ),
        (∑alpha∈((pieceAt B hc l kappa hi hs hd beta c).model.curves.short T).filter
          (FullFilling (pieceAt B hc l kappa hi hs hd beta c).model
            (pieceAt B hc l kappa hi hs hd beta c).boundary),
          primitiveWeight (pieceAt B hc l kappa hi hs hd beta c).model f T alpha)*
        (∑alpha∈((pieceAt B hc l kappa hi hs hd beta d).model.curves.short S).filter
          (FullFilling (pieceAt B hc l kappa hi hs hd beta d).model
            (pieceAt B hc l kappa hi hs hd beta d).boundary),
          primitiveWeight (pieceAt B hc l kappa hi hs hd beta d).model q S alpha)=
        recordWeight B hc l beta (carrierRecord B hc l beta P Y) f T*
          recordWeight B hc l beta (carrierRecord B hc l beta Q Z) q S:=by
  dsimp only
  obtain ⟨c,d,hcd,hY,hZ,hCover⟩:=disjoint_carriers_actual_children_cover_all_edges B hc l beta P Q Y Z hYZ
  refine ⟨c,d,hcd,hY,hZ,hCover,?_⟩
  intro f q T S
  exact congrArg₂ (fun x y:ℝ=>x*y)
    (actual_child_orbital_eq_preassigned_record B hc l beta W0 h _ _ _ _ c P Y hY f T)
    (actual_child_orbital_eq_preassigned_record B hc l beta W0 h _ _ _ _ d Q Z hZ q S)

end WP.V5.AHCommonMinimum

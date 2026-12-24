import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.Eligible

/-! Actual physical ordered carrier pairs inject into their ONE genuine
short union catalogue and actual eligible roots. The decoder is the two
actual open images, so injection is proved before every test weight. -/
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
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.DisjointCarriers
open WP.V5.NSSecond WP.V5.BoundedCodes WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance embeddingMinimumDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance embeddingMinimumFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)

/-- Original ordered active carrier pairs; each condition is an actual
geometric/value event, not a desired global correspondence or estimate. -/
def ActiveCarrierPair (SP:SupportingPieceClassics B hc) (f q:ℝ→ℝ) (T:ℝ):=
  {p:CarrierImage B hc SP×CarrierImage B hc SP//
    Disjoint p.1.val p.2.val ∧
    recordWeight B hc l beta (carrierRecord B hc l beta SP p.1) f T≠0 ∧
    recordWeight B hc l beta (carrierRecord B hc l beta SP p.2) q T≠0}

/-- The genuine finite actual target: physical short catalogue and ordered
eligible actual cut roots, retaining all seam/loop germs. -/
def PairCatalogueTarget (T:ℝ):=
  ΣF:ShortCatalogue B (2*T),
    {roots:Fin 2→Fin (recordDescriptor B hc l F.val F.property.2.1 F.property.2.2 beta).components//
      PairCutCover.Eligible (recordDescriptor B hc l F.val F.property.2.1 F.property.2.2 beta)
        (JointTopology.eulerCap (4*T)) roots}

def targetPiece {T:ℝ} (t:PairCatalogueTarget B hc l beta T) (i:Fin 2):IntrinsicPiece B:=
  recordPiece B hc l t.1.val t.1.property.2.1 t.1.property.2.2 beta (t.2.val i)

def targetImages {T:ℝ} (t:PairCatalogueTarget B hc l beta T):
    Set B.surface.Point×Set B.surface.Point:=
  ((targetPiece B hc l beta t 0).point '' intrinsicInterior (targetPiece B hc l beta t 0).model,
   (targetPiece B hc l beta t 1).point '' intrinsicInterior (targetPiece B hc l beta t 1).model)

variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (h:DeckRegularity B.surface)
include W0 h

/-- Every actual active physical pair gives a genuine target with both
literal component AH values. All later tests are preserved individually,
so signed clipping never relies on a product-only identity. -/
theorem active_carrier_pair_target (SP:SupportingPieceClassics B hc)
    (f q:ℝ→ℝ) (T:ℝ) (p:ActiveCarrierPair B hc l beta SP f q T):
    ∃t:PairCatalogueTarget B hc l beta T,
      targetImages B hc l beta t=(p.val.1.val,p.val.2.val) ∧
      ∀(f0:ℝ→ℝ)(T0:ℝ),
        (∑alpha∈((targetPiece B hc l beta t 0).model.curves.short T0).filter
          (FullFilling (targetPiece B hc l beta t 0).model (targetPiece B hc l beta t 0).boundary),
          primitiveWeight (targetPiece B hc l beta t 0).model f0 T0 alpha)=
          recordWeight B hc l beta (carrierRecord B hc l beta SP p.val.1) f0 T0 ∧
        (∑alpha∈((targetPiece B hc l beta t 1).model.curves.short T0).filter
          (FullFilling (targetPiece B hc l beta t 1).model (targetPiece B hc l beta t 1).boundary),
          primitiveWeight (targetPiece B hc l beta t 1).model f0 T0 alpha)=
          recordWeight B hc l beta (carrierRecord B hc l beta SP p.val.2) f0 T0:=by
  let Y:=p.val.1
  let Z:=p.val.2
  let F:=boundaryCatalogue B (normalizedPiece B hc l SP Y)∪
    boundaryCatalogue B (normalizedPiece B hc l SP Z)
  have hSimple:=disjoint_carrier_union_catalogue_simple B hc l SP SP Y Z
  have hDisjoint:=fun a ha b hb hab=>
    disjoint_carrier_union_catalogue_disjoint B hc l SP SP Y Z p.property.1 a b ha hb hab
  obtain ⟨hShort,roots,hEligible,hY,hZ,_hValues⟩:=
    active_disjoint_carrier_pair_eligible B hc l beta W0 h SP SP Y Z p.property.1 f q T
      p.property.2.1 p.property.2.2
  let F0:ShortCatalogue B (2*T):=⟨F,hShort,hSimple,hDisjoint⟩
  let t:PairCatalogueTarget B hc l beta T:=⟨F0,roots,hEligible⟩
  refine ⟨t,?_,?_⟩
  · exact congrArg₂ (fun x y:Set B.surface.Point=>(x,y)) hY.symm hZ.symm
  · intro f0 T0
    exact ⟨actual_child_orbital_eq_preassigned_record B hc l beta W0 h _ _ _ _ _ SP Y hY f0 T0,
      actual_child_orbital_eq_preassigned_record B hc l beta W0 h _ _ _ _ _ SP Z hZ f0 T0⟩

/-- A genuine weighted embedding, not a pool cardinal majorant. Injectivity
comes from the literal two open images and ORIGINAL carrier subtype ext,
retaining ordered roots and ruling out an extra exchange factor. -/
theorem exists_active_carrier_pair_embedding (SP:SupportingPieceClassics B hc)
    (f q:ℝ→ℝ) (T:ℝ):
    ∃i:ActiveCarrierPair B hc l beta SP f q T↪PairCatalogueTarget B hc l beta T,
      (∀p,targetImages B hc l beta (i p)=(p.val.1.val,p.val.2.val)) ∧
      ∀p (f0:ℝ→ℝ)(T0:ℝ),
        (∑alpha∈((targetPiece B hc l beta (i p) 0).model.curves.short T0).filter
          (FullFilling (targetPiece B hc l beta (i p) 0).model (targetPiece B hc l beta (i p) 0).boundary),
          primitiveWeight (targetPiece B hc l beta (i p) 0).model f0 T0 alpha)=
          recordWeight B hc l beta (carrierRecord B hc l beta SP p.val.1) f0 T0 ∧
        (∑alpha∈((targetPiece B hc l beta (i p) 1).model.curves.short T0).filter
          (FullFilling (targetPiece B hc l beta (i p) 1).model (targetPiece B hc l beta (i p) 1).boundary),
          primitiveWeight (targetPiece B hc l beta (i p) 1).model f0 T0 alpha)=
          recordWeight B hc l beta (carrierRecord B hc l beta SP p.val.2) f0 T0:=by
  choose enc hImages hValues using active_carrier_pair_target B hc l beta W0 h SP f q T
  have hInjective:Function.Injective enc:=by
    intro p s he
    have hImage:(p.val.1.val,p.val.2.val)=(s.val.1.val,s.val.2.val):=
      (hImages p).symm.trans ((congrArg (targetImages B hc l beta) he).trans (hImages s))
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hImage))
      (Subtype.ext (congrArg Prod.snd hImage))
  exact ⟨⟨enc,hInjective⟩,hImages,hValues⟩

end WP.V5.AHCommonMinimum

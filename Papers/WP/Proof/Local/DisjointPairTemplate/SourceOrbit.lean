import Papers.WP.Proof.Local.DisjointPairTemplate.Template
import Papers.WP.Proof.Local.PairCutCover.Orbits

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set
open scoped UpperHalfPlane MatrixGroups Classical Pointwise
namespace WP.V5.Stage1.DisjointTemplate
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.CutSimplicity
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- Original ordered two-root eligibility is covariant under a COMPLETE cut
isomorphism, including its half-side flips and inherited cusp labels. -/
theorem pair_eligible_transport {n r M : ℕ} {D E : MulticurveCutData n r}
    (e : D.Isomorphism E) (roots : Fin 2→Fin D.components) (he : PairCutCover.Eligible D M roots) :
    PairCutCover.Eligible E M (fun i=>e.vertexEquiv (roots i)):=by
  refine ⟨e.vertexEquiv.injective.comp he.1,?_,?_⟩
  · intro i
    rw [e.genus_eq,←e.boundaryCount_eq]
    exact he.2.1 i
  · intro j
    obtain ⟨b,i,hbi⟩:=he.2.2 j
    exact ⟨if e.flip j then b.rev else b,i,
      (e.edge_eq j b).symm.trans (congrArg e.vertexEquiv hbi)⟩

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (hcA : CompleteAmbient A)
  {g n : ℕ} (X : G.Moduli g n (fun _=>0))
local instance : DiscreteTopology ((chosenSourceLift (BorderedGeometry.surface (A.model g n X)))).group:=source_lift_discrete ((A.model g n X)).surface (chosenSourceLift (BorderedGeometry.surface (A.model g n X)))
local instance : IsCancelSMul ((chosenSourceLift (BorderedGeometry.surface (A.model g n X)))).group ℍ:=source_lift_free ((A.model g n X)).surface (chosenSourceLift (BorderedGeometry.surface (A.model g n X)))
variable (beta : Fin n≃ParabolicCuspClass ((chosenSourceLift (BorderedGeometry.surface (A.model g n X)))).group)
  (SP SQ : SupportingPieceClassics (A.model g n X) (hcA g n X))

/-- Exact actual two-carrier common-cut to the ORIGINAL numerical catalogue.
The stable/connected/Euler conditions are produced by the SAME actual cut.
No old orbitMem for a physical tuple, FN integral or WP estimate is inferred. -/
theorem source_disjoint_pair_unique_cut_catalogue
    (Y : CarrierImage (A.model g n X) (hcA g n X) SP) (Z : CarrierImage (A.model g n X) (hcA g n X) SQ)
    (hYZ : Disjoint Y.val Z.val) :
    let F:=boundaryCatalogue (A.model g n X) (normalizedPiece (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) SP Y)∪
      boundaryCatalogue (A.model g n X) (normalizedPiece (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) SQ Z)
    let kappa:=nativeEdges (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) F
    let hi:=nativeEdges_injective (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) F
    let hs:=nativeEdges_simple (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) F
      (disjoint_carrier_union_catalogue_simple (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) SP SQ Y Z)
    let hd:=nativeEdges_disjoint (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) F (fun a ha b hb hab=>
      disjoint_carrier_union_catalogue_disjoint (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) SP SQ Y Z hYZ a b ha hb hab)
    let D:=cutData (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) kappa hi hs hd beta
    ∃!o : T.Orbit g n F.card,Nonempty (D.Isomorphism (T.cut o)):=
  let F:=boundaryCatalogue (A.model g n X) (normalizedPiece (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) SP Y)∪
    boundaryCatalogue (A.model g n X) (normalizedPiece (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) SQ Z)
  let kappa:=nativeEdges (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) F
  let hi:=nativeEdges_injective (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) F
  let hs:=nativeEdges_simple (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) F
    (disjoint_carrier_union_catalogue_simple (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) SP SQ Y Z)
  let hd:=nativeEdges_disjoint (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) F (fun a ha b hb hab=>
    disjoint_carrier_union_catalogue_disjoint (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) SP SQ Y Z hYZ a b ha hb hab)
  let D:=cutData (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) kappa hi hs hd beta
  let he:=cut_euler (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) kappa hi hs hd beta (A.topology g n X).2 (A.cusped g n X)
  let he' : (∑c : Fin D.components,D.genus c)+F.card+1=g+D.components:=
    he.trans (congrArg (fun a : ℕ=>a+D.components) (A.topology g n X).1)
  let ex:=T.cut_realizes D (cut_stable (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) kappa hi hs hd beta)
    (cut_connected (A.model g n X) (hcA g n X) (chosenSourceLift (BorderedGeometry.surface (A.model g n X))) kappa hi hs hd beta) he'
  ⟨ex.choose,ex.choose_spec,fun p hp=>T.cut_classifies p ex.choose ⟨hp.some.symm.trans ex.choose_spec.some⟩⟩

end WP.V5.Stage1.DisjointTemplate

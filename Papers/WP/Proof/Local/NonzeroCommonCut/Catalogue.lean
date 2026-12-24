import Papers.WP.Proof.Local.NonzeroCommonCut.Pair

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.NonzeroCommonCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))

private theorem incident_sourceCurve_mem_child_catalogue
    (c : Fin (cutData B hc l kappa hi hs hd beta).components) (e : Fin r) (b : Fin 2)
    (hb : (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c) :
    sourceCurve B hc l kappa e∈boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta c):=by
  let q : {p : Fin r×Fin 2//(cutData B hc l kappa hi hs hd beta).edgeVertex p=c}:=⟨(e,b),hb⟩
  let j : Fin (pieceAt B hc l kappa hi hs hd beta c).model.boundaries:=
    (halfSideEquiv B hc l kappa hi hs hd beta c).symm q
  have hj : halfSideEquiv B hc l kappa hi hs hd beta c j=q:=Equiv.apply_symm_apply _ q
  have he: (pieceAt B hc l kappa hi hs hd beta c).primitiveProjection
      ((pieceAt B hc l kappa hi hs hd beta c).boundary.curve j)=sourceCurve B hc l kappa e:=by
    have hh:=boundary_eq B hc l kappa hi hs hd beta c j
    rw [hj] at hh
    exact hh
  exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he⟩

/-- A TRUE all-edge cover by two actual children recovers EXACTLY the
original deduplicated cut catalogue as their union. Full formal half-side
multiplicity, including loops/shared seams, remains in cutData. -/
theorem actual_child_pair_boundary_catalogue
    (c d : Fin (cutData B hc l kappa hi hs hd beta).components)
    (hCover : ∀e : Fin r,∃b : Fin 2,
      (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c ∨
        (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=d) :
    boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta c)∪
      boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta d)=
        Finset.univ.image (sourceCurve B hc l kappa):=by
  have hSub (v : Fin (cutData B hc l kappa hi hs hd beta).components) :
      boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta v)⊆
        Finset.univ.image (sourceCurve B hc l kappa):=by
    intro gamma hm
    obtain ⟨j,_hj,rfl⟩:=Finset.mem_image.mp hm
    exact Finset.mem_image.mpr ⟨(halfSideEquiv B hc l kappa hi hs hd beta v j).val.1,
      Finset.mem_univ _,(boundary_eq B hc l kappa hi hs hd beta v j).symm⟩
  ext gamma
  constructor
  · intro hm
    exact (Finset.union_subset (hSub c) (hSub d)) hm
  · intro hm
    obtain ⟨e,_he,rfl⟩:=Finset.mem_image.mp hm
    obtain ⟨b,hbc|hbd⟩:=hCover e
    · exact Finset.mem_union_left _ (incident_sourceCurve_mem_child_catalogue B hc l beta kappa hi hs hd c e b hbc)
    · exact Finset.mem_union_right _ (incident_sourceCurve_mem_child_catalogue B hc l beta kappa hi hs hd d e b hbd)

/-- The nonzero ordered native pair genuinely decodes to ORIGINAL disjoint
carriers with the SAME complete union catalogue and exact physical product.
The edge-cover clause eliminates unrelated extra cut edges by proof. -/
theorem nonzero_covering_pair_original_catalogue
    (h : DeckRegularity B.surface) (SP SQ : SupportingPieceClassics B hc)
    (c d : Fin (cutData B hc l kappa hi hs hd beta).components) (hcd : c≠d)
    (hCover : ∀e : Fin r,∃b : Fin 2,
      (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c ∨
        (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=d)
    (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)
    (hf : Measurable f) (hq : Measurable q)
    (hn : actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)*
      actualFibre S k q (actualComponentCoreGroup B hc h l kappa hi hs hd beta d)≠0) :
    ∃(Y : CarrierImage B hc SP) (Z : CarrierImage B hc SQ),Disjoint Y.val Z.val ∧
      Y.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model ∧
      Z.val=(pieceAt B hc l kappa hi hs hd beta d).point ''
        intrinsicInterior (pieceAt B hc l kappa hi hs hd beta d).model ∧
      boundaryCatalogue B (normalizedPiece B hc l SP Y)∪boundaryCatalogue B (normalizedPiece B hc l SQ Z)=
        Finset.univ.image (sourceCurve B hc l kappa) ∧
      physicalCarrierFibre B hc h SP R j f Y*physicalCarrierFibre B hc h SQ S k q Z=
        actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)*
          actualFibre S k q (actualComponentCoreGroup B hc h l kappa hi hs hd beta d):=by
  obtain ⟨Y,Z,hDisj,hY,hZ,hValue⟩:=nonzero_child_pair_original_physical
    B hc h l beta kappa hi hs hd SP SQ c d hcd R S j k f q hf hq hn
  refine ⟨Y,Z,hDisj,hY,hZ,?_,hValue⟩
  rw [normalized_catalogue B hc l SP Y (pieceAt B hc l kappa hi hs hd beta c)
    (pieceAt_region B hc l kappa hi hs hd beta c) (pieceAt_boundaryData B hc l kappa hi hs hd beta c) hY.symm,
    normalized_catalogue B hc l SQ Z (pieceAt B hc l kappa hi hs hd beta d)
      (pieceAt_region B hc l kappa hi hs hd beta d) (pieceAt_boundaryData B hc l kappa hi hs hd beta d) hZ.symm]
  exact actual_child_pair_boundary_catalogue B hc l beta kappa hi hs hd c d hCover

end WP.V5.Stage1.NonzeroCommonCut

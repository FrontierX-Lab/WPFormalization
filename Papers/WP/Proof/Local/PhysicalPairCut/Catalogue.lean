import Papers.WP.Proof.Local.PhysicalPairCut.Summation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PhysicalPairCut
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



/-- Full actual half-side incidence recovers the complete original
physical boundary catalogue, including repeated sides before deduplication. -/
theorem physical_pair_in_cut_catalogue_eq (M : ℕ) (P Q : SupportingPieceClassics B hc)
    (YZ : CarrierImage B hc P×CarrierImage B hc Q)
    (hp : PhysicalPairInCut B hc l beta kappa hi hs hd M P Q YZ) :
    boundaryCatalogue B (normalizedPiece B hc l P YZ.1)∪
      boundaryCatalogue B (normalizedPiece B hc l Q YZ.2)=Finset.univ.image (sourceCurve B hc l kappa):=by
  obtain ⟨roots,hY,hZ⟩:=hp
  rw [normalized_catalogue B hc l P YZ.1 (pieceAt B hc l kappa hi hs hd beta (roots.val 0))
    (pieceAt_region B hc l kappa hi hs hd beta (roots.val 0))
    (pieceAt_boundaryData B hc l kappa hi hs hd beta (roots.val 0)) hY.symm,
    normalized_catalogue B hc l Q YZ.2 (pieceAt B hc l kappa hi hs hd beta (roots.val 1))
    (pieceAt_region B hc l kappa hi hs hd beta (roots.val 1))
    (pieceAt_boundaryData B hc l kappa hi hs hd beta (roots.val 1)) hZ.symm]
  apply NonzeroCommonCut.actual_child_pair_boundary_catalogue B hc l beta kappa hi hs hd
  intro e
  obtain ⟨b,i,hi0⟩:=roots.property.2.2 e
  fin_cases i
  · exact ⟨b,Or.inl hi0⟩
  · exact ⟨b,Or.inr hi0⟩

/-- The actual canonical catalogue source curves are exactly the original
physical curve Finset, without an isomorphism or recording multiplicity. -/
theorem sourceCurve_nativeEdges_image (F : Finset B.curves.Primitive) :
    Finset.univ.image (sourceCurve B hc l (nativeEdges B hc l F))=F:=by
  ext gamma
  constructor
  · intro hm
    obtain ⟨i,_hi,he⟩:=Finset.mem_image.mp hm
    exact (sourceCurve_range B hc l F gamma).mpr ⟨i,he⟩
  · intro hm
    obtain ⟨i,hi0⟩:=(sourceCurve_range B hc l F gamma).mp hm
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi0⟩

/-- Literal physical-pair association to one original short catalogue. -/
abbrev CatalogueAssociation {W : ℝ} (M : ℕ) (P Q : SupportingPieceClassics B hc)
    (F : ShortCatalogue B W) (YZ : CarrierImage B hc P×CarrierImage B hc Q) : Prop:=
  PhysicalPairInCut B hc l beta (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
    (nativeEdges_simple B hc l F.val F.property.2.1)
    (nativeEdges_disjoint B hc l F.val F.property.2.2) M P Q YZ

/-- Association itself proves the exact original union catalogue. -/
theorem catalogue_association_eq_union {W : ℝ} (M : ℕ) (P Q : SupportingPieceClassics B hc)
    (F : ShortCatalogue B W) (YZ : CarrierImage B hc P×CarrierImage B hc Q)
    (hp : CatalogueAssociation B hc l beta M P Q F YZ) :
    F.val=boundaryCatalogue B (normalizedPiece B hc l P YZ.1)∪
      boundaryCatalogue B (normalizedPiece B hc l Q YZ.2):=by
  have hh:=physical_pair_in_cut_catalogue_eq B hc l beta (nativeEdges B hc l F.val)
    (nativeEdges_injective B hc l F.val) (nativeEdges_simple B hc l F.val F.property.2.1)
    (nativeEdges_disjoint B hc l F.val F.property.2.2) M P Q YZ hp
  rw [sourceCurve_nativeEdges_image B hc l F.val] at hh
  exact hh.symm

/-- An original ordered physical pair belongs to AT MOST ONE full
catalogue. Thus neither seam labels nor unrelated extra edges create copies. -/
theorem catalogue_association_unique {W : ℝ} (M : ℕ) (P Q : SupportingPieceClassics B hc)
    (F G : ShortCatalogue B W) (YZ : CarrierImage B hc P×CarrierImage B hc Q)
    (hF : CatalogueAssociation B hc l beta M P Q F YZ)
    (hG : CatalogueAssociation B hc l beta M P Q G YZ) : F=G:=by
  apply Subtype.ext
  exact (catalogue_association_eq_union B hc l beta M P Q F YZ hF).trans
    (catalogue_association_eq_union B hc l beta M P Q G YZ hG).symm

end WP.V5.Stage1.PhysicalPairCut

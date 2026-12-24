import Papers.WP.Proof.Local.NonzeroCommonCut.Catalogue
import Papers.WP.Proof.Local.ActualWindowRecords.PieceCovariance

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.GlobalPairWindows
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.DisjointCarriers
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutSupport WP.V5.WindowRecords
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

/-- Pointwise original curve membership is EXACTLY a true half-side
incidence at the original child; no loop germ or seam is discarded. -/
theorem sourceCurve_mem_child_catalogue_iff
    (c : Fin (cutData B hc l kappa hi hs hd beta).components) (e : Fin r) :
    sourceCurve B hc l kappa e∈boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta c) ↔
      ∃b : Fin 2,(cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c:=by
  constructor
  · intro hm
    obtain ⟨j,_hj,hj⟩:=Finset.mem_image.mp hm
    exact actual_child_incident_at_original_boundary B hc l beta kappa hi hs hd
      (pieceAt B hc l kappa hi hs hd beta c) (pieceAt_region B hc l kappa hi hs hd beta c) c rfl j e hj
  · rintro ⟨b,hb⟩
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

/-- Two-root edge cover is equivalent to equality of the SAME actual full
union catalogue. This equivalence is independent of edge enumeration. -/
theorem pair_edge_cover_iff_catalogue
    (c d : Fin (cutData B hc l kappa hi hs hd beta).components) :
    (∀e : Fin r,∃b : Fin 2,(cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c ∨
      (cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=d) ↔
      boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta c)∪
        boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta d)=
          Finset.univ.image (sourceCurve B hc l kappa):=by
  constructor
  · exact NonzeroCommonCut.actual_child_pair_boundary_catalogue B hc l beta kappa hi hs hd c d
  · intro hcat e
    have hm : sourceCurve B hc l kappa e∈boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta c)∪
        boundaryCatalogue B (pieceAt B hc l kappa hi hs hd beta d):=by
      rw [hcat]
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
    rcases Finset.mem_union.mp hm with hc0|hd0
    · obtain ⟨b,hb⟩:=(sourceCurve_mem_child_catalogue_iff B hc l beta kappa hi hs hd c e).mp hc0
      exact ⟨b,Or.inl hb⟩
    · obtain ⟨b,hb⟩:=(sourceCurve_mem_child_catalogue_iff B hc l beta kappa hi hs hd d e).mp hd0
      exact ⟨b,Or.inr hb⟩

end WP.V5.Stage1.GlobalPairWindows

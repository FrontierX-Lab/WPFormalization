import Papers.WP.Proof.Local.OverlapUnion.Graphs
import Papers.WP.Proof.Local.JointAreaSource.ActualArea
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Perimeter

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane Classical BigOperators ENNReal
universe u v
namespace WP.V5.Stage1.OverlapUnion
open WP.V5.Local WP.V5.Local.Joint
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
open WP.V5.Stage1.FinitePrimitive WP.Critical.ShortConfiguration

/-- The SAME actual union graph has a genuine normalized supporting piece
containing both original carrier interiors, with sharp twice-union-length
area and whole formal perimeter. No area/perimeter/choice field is added.
The conclusion existentially exposes ordinary raw support data, rather than
hiding the computed classical factory in the public theorem type. -/
theorem actual_overlapping_support_union (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (l : SL2Lift (sourceDeck B.surface))
    (s t : Finset B.curves.Primitive) (Ps : SupportingPieceData B s) (Pt : SupportingPieceData B t)
    (hs : IsPreconnected (carrier B s)) (ht : IsPreconnected (carrier B t))
    (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
    (hOver : ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∩
      (Pt.piece.point '' intrinsicInterior Pt.piece.model)).Nonempty) :
    ∃ Pu : SupportingPieceData B (s ∪ t),
      ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∪
        (Pt.piece.point '' intrinsicInterior Pt.piece.model)) ⊆
          Pu.piece.point '' intrinsicInterior Pu.piece.model ∧
      IsConnected (Pu.piece.point '' intrinsicInterior Pu.piece.model) ∧
      Pu.piece.model.surface.area univ ≤ 2*ENNReal.ofReal (∑ γ ∈ s ∪ t, B.curves.length γ) ∧
      boundaryLength Pu.piece.boundary ≤ 2*∑ γ ∈ s ∪ t, B.curves.length γ := by
  obtain ⟨p,hps,_hpt⟩ := overlapping_support_graphs_meet B hc s t Ps Pt hOver
  obtain ⟨γ,hγ,_hpγ⟩ := mem_iUnion₂.mp hps
  have hu : (s ∪ t).Nonempty := ⟨γ,Finset.mem_union_left t hγ⟩
  have hconn := overlapping_carrier_union_preconnected B hc s t Ps Pt hs ht hOver
  have hNu : 2 ≤ (s ∪ t).card ∨ ∃ γ ∈ s ∪ t, ¬SimpleTrace B γ := by
    rcases hNon with hn | ⟨γ,hγ,hn⟩
    · exact Or.inl (hn.trans (Finset.card_le_card Finset.subset_union_left))
    · exact Or.inr ⟨γ,Finset.mem_union_left t hγ,hn⟩
  let Pu := (originalSupportingPieces B hc l).support (s ∪ t) hu hconn hNu
  have hPs : Ps.piece.point '' intrinsicInterior Ps.piece.model ⊆
      Pu.piece.point '' intrinsicInterior Pu.piece.model :=
    Ps.minimal Pu.piece Pu.region Pu.boundary
      (fun γ hγ => Pu.contains γ (Finset.mem_union_left t hγ))
  have hPt : Pt.piece.point '' intrinsicInterior Pt.piece.model ⊆
      Pu.piece.point '' intrinsicInterior Pu.piece.model :=
    Pt.minimal Pu.piece Pu.region Pu.boundary
      (fun γ hγ => Pu.contains γ (Finset.mem_union_right s hγ))
  have hInt : IsConnected (Pu.piece.point '' intrinsicInterior Pu.piece.model) := by
    obtain ⟨q,hq,_⟩ := hOver
    exact ⟨⟨q,hPs hq⟩,Pu.piece.image_connected⟩
  refine ⟨Pu,union_subset hPs hPt,hInt,?_,?_⟩
  · let : PreconnectedSpace (catalogueNetwork B hc l (s ∪ t)).support :=
      catalogueNetwork_preconnected B hc l (s ∪ t) hconn
    exact JointAreaSource.actual_catalogue_area_le_twice_original_periods B hc l (s ∪ t)
      (catalogueBasepoint B (s ∪ t) hu) (catalogueBasepoint_mem B (s ∪ t) hu) hNu
  · exact originalSupportingPieces_boundaryLength_le B hc l (s ∪ t) hu hconn hNu

end WP.V5.Stage1.OverlapUnion

import Papers.WP.Proof.Local.ClusterHulls.ProjectedHulls

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane Classical BigOperators
universe u v
namespace WP.V5.Stage1.OverlapUnion
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

/-- Literal physical union of the original finite geodesic catalogues. -/
theorem carrier_union (B : BorderedGeometry.{u,v}) (s t : Finset B.curves.Primitive) :
    carrier B (s ∪ t) = carrier B s ∪ carrier B t := by
  ext p
  constructor
  · intro hp
    obtain ⟨γ,hγ,hpγ⟩ := mem_iUnion₂.mp hp
    rcases Finset.mem_union.mp hγ with hγ | hγ
    · exact Or.inl (mem_iUnion₂.mpr ⟨γ,hγ,hpγ⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨γ,hγ,hpγ⟩)
  · rintro (hp | hp)
    · obtain ⟨γ,hγ,hpγ⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion₂.mpr ⟨γ,Finset.mem_union_left t hγ,hpγ⟩
    · obtain ⟨γ,hγ,hpγ⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion₂.mpr ⟨γ,Finset.mem_union_right s hγ,hpγ⟩

/-- Overlap of genuine normalized minimal interiors forces the actual
filling graphs to meet. This is a proved consequence of the existing actual
line-hull theorem, not an extra hypothesis about the pair. -/
theorem overlapping_support_graphs_meet (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (s t : Finset B.curves.Primitive)
    (Ps : SupportingPieceData B s) (Pt : SupportingPieceData B t)
    (hOver : ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∩
      (Pt.piece.point '' intrinsicInterior Pt.piece.model)).Nonempty) :
    (carrier B s ∩ carrier B t).Nonempty := by
  by_contra hn
  have hd : Disjoint (carrier B s) (carrier B t) := disjoint_left.mpr
    (fun _ hp hq => hn ⟨_,hp,hq⟩)
  obtain ⟨p,hp,hq⟩ := hOver
  exact disjoint_left.mp (WP.V5.Local.ClusterHulls.supporting_interiors_disjoint
    B hc s t Ps Pt hd) hp hq

/-- The same literal union graph is connected, before any support is made. -/
theorem overlapping_carrier_union_preconnected (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (s t : Finset B.curves.Primitive)
    (Ps : SupportingPieceData B s) (Pt : SupportingPieceData B t)
    (hs : IsPreconnected (carrier B s)) (ht : IsPreconnected (carrier B t))
    (hOver : ((Ps.piece.point '' intrinsicInterior Ps.piece.model) ∩
      (Pt.piece.point '' intrinsicInterior Pt.piece.model)).Nonempty) :
    IsPreconnected (carrier B (s ∪ t)) := by
  rw [carrier_union]
  exact IsPreconnected.union' (overlapping_support_graphs_meet B hc s t Ps Pt hOver) hs ht

/-- Primitive lengths retain multiplicity correctly: shared primitives are
not counted twice in the union. No intersection-number estimate is used. -/
theorem union_period_sum_le (B : BorderedGeometry.{u,v}) (s t : Finset B.curves.Primitive) :
    (∑ γ ∈ s ∪ t, B.curves.length γ) ≤
      (∑ γ ∈ s, B.curves.length γ) + ∑ γ ∈ t, B.curves.length γ := by
  have he := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := fun γ => B.curves.length γ)
  have hn : 0 ≤ ∑ γ ∈ s ∩ t, B.curves.length γ :=
    Finset.sum_nonneg (fun γ _ => (B.curves.representative γ).period_pos.le)
  linarith

end WP.V5.Stage1.OverlapUnion

import Papers.WP.Proof.Geometry.ActualCarrierWall.Neighborhood

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierWall
open Set Metric WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open FiniteCut ConvexDomain PrimitiveAxisBridge

/-- The actual path component of arbitrary finite primitive lifts, lying
in C and meeting a genuine boundary wall, is exactly that FULL wall.
Local finiteness is proved from the actual primitive periods and discrete
ambient action; no simple/disjoint cut or desired incidence is a premise. -/
theorem pathComponent_eq_wall (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (F : Finset (Classes.Primitive Γ)) (z : ℍ)
    (C : Set ℍ) (hC : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) (hPC : pathComponentIn (upstairsCut Γ F) z ⊆ C)
    (hMeet : (pathComponentIn (upstairsCut Γ F) z ∩ i.val).Nonempty) :
    pathComponentIn (upstairsCut Γ F) z = i.val := by
  obtain ⟨x, hx, hxi⟩ := hMeet
  have hz : z ∈ upstairsCut Γ F := hx.source_mem
  let : PreconnectedSpace (pathComponentIn (upstairsCut Γ F) z) :=
    Subtype.preconnectedSpace (isPathConnected_pathComponentIn hz).isConnected.isPreconnected
  have hclosedWall : IsClosed i.val := by
    obtain ⟨P, hP, _⟩ := i.property
    rw [← hP]
    exact (isometry_conjugateAxis P).isClosedEmbedding.isClosed_range
  have hclosed : IsClosed {p : pathComponentIn (upstairsCut Γ F) z | p.val ∈ i.val} :=
    hclosedWall.preimage continuous_subtype_val
  have hopen : IsOpen {p : pathComponentIn (upstairsCut Γ F) z | p.val ∈ i.val} := by
    rw [Metric.isOpen_iff]
    intro p hpi
    obtain ⟨r, hr, he⟩ := wall_neighborhood Γ F z C hC o ho i hPC p.val p.property hpi
    refine ⟨r, hr, ?_⟩
    intro q hq
    have hq' : q.val ∈ ball p.val r ∩ upstairsCut Γ F := ⟨hq, q.property.target_mem⟩
    exact (he ▸ hq').2
  have hall : {p : pathComponentIn (upstairsCut Γ F) z | p.val ∈ i.val} = univ :=
    (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨x, hx⟩, hxi⟩)
  apply Subset.antisymm
  · intro y hy
    have hm : (⟨y, hy⟩ : pathComponentIn (upstairsCut Γ F) z) ∈
        {p : pathComponentIn (upstairsCut Γ F) z | p.val ∈ i.val} := by
      rw [hall]
      exact mem_univ _
    exact hm
  · exact (wall_is_lift_line Γ F z C hC o ho i hPC x hx hxi).2

end WP.V5.Stage1.CarrierWall

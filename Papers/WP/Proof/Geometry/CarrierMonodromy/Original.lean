import Papers.WP.Proof.Geometry.CarrierMonodromy.Components
import Papers.WP.Proof.External.ShortSupportingPieceGeometry

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CarrierComponents
open Set
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Critical.ShortConfiguration WP.V5.Local WP.V5.Local.Joint

/-- The paper's original connected-component fibre is literally the relative
connected component, retaining its actual original source and chosen point. -/
theorem liftedCarrierComponent_eq_connectedComponentIn
    (B : BorderedGeometry.{u,v}) (s : Finset B.curves.Primitive) (z : ℍ)
    (hz : B.surface.project z ∈ carrier B s) :
    liftedCarrierComponent B s (ConnectedComponents.mk ⟨z, hz⟩) =
      connectedComponentIn (B.surface.project ⁻¹' carrier B s) z := by
  rw [connectedComponentIn_eq_image (F := B.surface.project ⁻¹' carrier B s) (x := z) hz]
  ext w
  constructor
  · rintro ⟨hw, he⟩
    exact ⟨⟨w, hw⟩, ConnectedComponents.coe_eq_coe'.mp he, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.property, ConnectedComponents.coe_eq_coe'.mpr hw⟩

/-- Honest congruence across equal actual carrier sets, including the
basepoint membership proofs in the dependent monodromy definition. -/
theorem carrierDeckGroup_congr (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (l : SL2Lift (sourceDeck S)) (K T : Set S.Point) (h : K = T)
    (z : ℍ) (hzK : S.project z ∈ K) (hzT : S.project z ∈ T) :
    CarrierMonodromy.carrierDeckGroup S hc l K z hzK =
      CarrierMonodromy.carrierDeckGroup S hc l T z hzT := by
  cases h
  rfl

/-- The actual monodromy subgroup is the setwise stabilizer of EXACTLY the
original liftedCarrierComponent used by SupportingPieceData, once the actual
finite graph support is identified with the original primitive carrier. -/
theorem carrierDeckGroup_eq_original_lifted_stabilizer
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) (hN : N.support = carrier B s)
    (z : ℍ) (hz : B.surface.project z ∈ carrier B s) :
    CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz =
      MulAction.stabilizer l.group (liftedCarrierComponent B s (ConnectedComponents.mk ⟨z, hz⟩)) := by
  have h := carrierDeckGroup_eq_connected_stabilizer B.surface hc l N z (hN.symm ▸ hz)
  have hG := carrierDeckGroup_congr B.surface hc l N.support (carrier B s) hN z (hN.symm ▸ hz) hz
  have hC := congrArg (fun K : Set B.surface.Point => connectedComponentIn (B.surface.project ⁻¹' K) z) hN
  exact hG.symm.trans (h.trans ((congrArg (MulAction.stabilizer l.group) hC).trans
    (congrArg (MulAction.stabilizer l.group)
      (liftedCarrierComponent_eq_connectedComponentIn B s z hz).symm)))

/-- A true generating set, bounded by actual graph edges, for the stabilizer
of the SAME original lifted geodesic carrier. No support-existence field. -/
theorem original_lifted_stabilizer_generators
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support = carrier B s) (z : ℍ) (hz : B.surface.project z ∈ carrier B s) :
    ∃ t : Finset l.group,
      Subgroup.closure (t : Set l.group) =
        MulAction.stabilizer l.group (liftedCarrierComponent B s (ConnectedComponents.mk ⟨z, hz⟩)) ∧
      t.card ≤ Nat.card N.Edge := by
  obtain ⟨t, ht, hcard⟩ := CarrierMonodromy.carrierDeckGroup_generators B.surface hc l N z (hN.symm ▸ hz)
  have hG := carrierDeckGroup_congr B.surface hc l N.support (carrier B s) hN z (hN.symm ▸ hz) hz
  exact ⟨t, ht.trans (hG.trans (carrierDeckGroup_eq_original_lifted_stabilizer B hc l s N hN z hz)), hcard⟩

end WP.V5.Stage1.CarrierComponents

import Papers.WP.Proof.Geometry.ActualCarrierCore.Equality

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierHull
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)

/-- Faithful SAME-source PSL transport of the actual based image subgroup. -/
def carrierGroupEquiv :
    CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz ≃*
      carrierPSLGroup B hc l s z hz :=
  Subgroup.equivMapOfInjective _ (pslHom B.surface l) (pslHom_injective B.surface l)

/-- True finite generators survive the effective PSL transport, with their
original physical graph edge bound. -/
theorem carrierPSLGroup_generators (N : EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace N.support] (hN : N.support = carrier B s) :
    ∃ t : Finset PSL2, Subgroup.closure (t : Set PSL2) = carrierPSLGroup B hc l s z hz ∧
      t.card ≤ Nat.card N.Edge := by
  classical
  have hzN : B.surface.project z ∈ N.support := hN.symm ▸ hz
  obtain ⟨t, ht, hcard⟩ := CarrierMonodromy.carrierDeckGroup_generators B.surface hc l N z hzN
  have ht' : Subgroup.closure (t : Set l.group) =
      CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz := by
    simpa only [hN] using ht
  refine ⟨t.image (pslHom B.surface l), ?_, Finset.card_image_le.trans hcard⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, ht']
  rfl

theorem carrierPSLGroup_finitelyGenerated (N : EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace N.support] (hN : N.support = carrier B s) :
    (carrierPSLGroup B hc l s z hz).FG := by
  obtain ⟨t, ht, _⟩ := carrierPSLGroup_generators B hc l s z hz N hN
  exact ⟨t, ht⟩

/-- The exact original nonannular alternative gives a genuine noncyclic
effective image subgroup, rather than an arbitrary non-elementary field. -/
theorem carrierPSLGroup_not_isCyclic (N : EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace N.support] (hN : N.support = carrier B s)
    (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ) :
    ¬IsCyclic (carrierPSLGroup B hc l s z hz) := by
  intro hcyc
  let : IsCyclic (carrierPSLGroup B hc l s z hz) := hcyc
  have hcycSL := isCyclic_of_injective (carrierGroupEquiv B hc l s z hz).toMonoidHom
    (carrierGroupEquiv B hc l s z hz).injective
  have hzN : B.surface.project z ∈ N.support := hN.symm ▸ hz
  have hnot := CarrierAxes.carrierDeckGroup_not_isCyclic_of_nonannular
    B hc l s N hN hNon z hzN
  have he : CarrierMonodromy.carrierDeckGroup B.surface hc l N.support z hzN =
      CarrierMonodromy.carrierDeckGroup B.surface hc l (carrier B s) z hz := by
    congr 1
  rw [he] at hnot
  exact hnot hcycSL

end WP.V5.Stage1.CarrierHull

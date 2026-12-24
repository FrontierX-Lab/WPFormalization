import Papers.WP.Proof.Geometry.CarrierPrimitiveAxes.Simplicity
import Papers.WP.Proof.External.ShortSupportingPieceGeometry

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierAxes
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

/-- Exact original NONANNULAR alternative for a finite connected geodesic
carrier now implies noncyclicity of its ACTUAL based image subgroup. Neither
non-elementarity nor a filled/minimal supporting piece is a source field. -/
theorem carrierDeckGroup_not_isCyclic_of_nonannular
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
    (hN : N.support = carrier B s)
    (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
    (z : ℍ) (hz : B.surface.project z ∈ N.support) :
    ¬IsCyclic (CarrierMonodromy.carrierDeckGroup B.surface hc l N.support z hz) := by
  have htrace : ∀ γ ∈ s, B.curves.trace γ ⊆ N.support := by
    intro γ hγ
    rw [hN]
    exact fun _ hp => mem_iUnion₂.mpr ⟨γ, hγ, hp⟩
  rcases hNon with hcard | ⟨γ, hγ, hns⟩
  · obtain ⟨γ, hγ, δ, hδ, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hcard)
    exact carrierDeckGroup_not_isCyclic_of_two_classes B.surface hc B.curves l N z hz
      γ δ hne (htrace γ hγ) (htrace δ hδ)
  · exact carrierDeckGroup_not_isCyclic_of_nonsimple B.surface hc B.curves l N z hz γ (htrace γ hγ) hns

end WP.V5.Stage1.CarrierAxes

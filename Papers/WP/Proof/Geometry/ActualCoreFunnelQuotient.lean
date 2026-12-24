import Papers.WP.Proof.Geometry.ActualCoreFunnelComponents
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.QuotientRange

/-! The actual convex-core exterior is locally the genuine original
cyclic quotient, with its exact projection throughout the full halfplane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open PrimitiveAxisBridge WP.External.HyperbolicPacking
open WP.V5.Stage1.MarkedQuotientTransport

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
variable (C : Set ℍ) (hInv : Invariant G C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
variable (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
variable (i : BoundaryWall C) (u : PrimitiveAxis (DeckGroup G) univ) (hu : range u.axis = i.val)

include hInv hc hconv hgeo hu in
/-- The full genuine outside halfplane has the exact original open cyclic
quotient homeomorphism, with pointwise agreement on the original projection. -/
theorem actual_wallOutside_quotient_homeomorph :
    let K := Subgroup.zpowers (((deckEquiv G).symm u.deck : G) : SL(2, ℝ))
    let U := wallOutside C o ho i
    ∃ E : (OrbitSurface.projection K '' U) ≃ₜ (OrbitSurface.projection G '' U),
      ∀ x : U, (E (imageProjection (OrbitSurface.projection K) U x)).val =
        OrbitSurface.projection G x.val := by
  let d : G := (deckEquiv G).symm u.deck
  let K := Subgroup.zpowers (d : SL(2, ℝ))
  let U := wallOutside C o ho i
  have hU := isOpen_wallOutside C o ho i
  have hFib (x y : U) : OrbitSurface.projection K x.val = OrbitSurface.projection K y.val ↔
      OrbitSurface.projection G (id x.val) = OrbitSurface.projection G (id y.val) := by
    change OrbitSurface.projection K x.val = OrbitSurface.projection K y.val ↔
      OrbitSurface.projection G x.val = OrbitSurface.projection G y.val
    rw [wallOutside_projection_eq_iff_zpower C o ho G hInv hc hconv hgeo i u hu x.property y.property,
      OrbitSurface.projection_eq_iff]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp b.property
      refine ⟨n,?_⟩
      change (b : SL(2, ℝ)) • x.val = y.val at hb
      change (d : SL(2, ℝ)) ^ n • x.val = y.val
      rw [hn]
      exact hb
    · rintro ⟨n,hn⟩
      exact ⟨⟨(d : SL(2, ℝ)) ^ n,Subgroup.zpow_mem_zpowers _ _⟩,hn⟩
  obtain ⟨E,hE⟩ := quotient_image_homeomorph (OrbitSurface.projection K)
    (OrbitSurface.projection G) (OrbitSurface.isOpenQuotientMap_projection K)
    (OrbitSurface.isOpenQuotientMap_projection G) U hU id hU.isOpenEmbedding_subtypeVal hFib
  let H := Homeomorph.setCongr (congrArg (fun V => OrbitSurface.projection G '' V) (Set.image_id U))
  exact ⟨E.trans H,fun x => hE x⟩

end WP.Geometry.HyperbolicModel.ConvexDomain

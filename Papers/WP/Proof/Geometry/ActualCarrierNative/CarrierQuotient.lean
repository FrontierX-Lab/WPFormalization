import Papers.WP.Proof.Geometry.ActualCarrierNative.Core

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierNative
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)

/-- The actual path carrier in the COMPLETE inherited orbit quotient. -/
def quotientCarrier : Set (OrbitSurface (inheritedLift B hc l s z hz).group) :=
  OrbitSurface.projection (inheritedLift B hc l s z hz).group '' CarrierHull.liftedPathCarrier B s z

/-- Fibers on the actual path carrier are precisely the true monodromy
orbits. No embedded core or supporting-piece premise is used. -/
theorem projection_eq_iff_on_pathCarrier (x y : ℍ)
    (hx : x ∈ CarrierHull.liftedPathCarrier B s z)
    (hy : y ∈ CarrierHull.liftedPathCarrier B s z) :
    OrbitSurface.projection (inheritedLift B hc l s z hz).group x =
      OrbitSurface.projection (inheritedLift B hc l s z hz).group y ↔
        B.surface.project x = B.surface.project y := by
  constructor
  · intro he
    exact congrArg (ambientMap B hc l s z hz) he
  · intro he
    obtain ⟨d, hd⟩ := (CoherentLift.source_lift_projection_eq_iff B.surface hc l x y).mp he
    change d • x = y at hd
    have hp : JoinedIn (B.surface.project ⁻¹' carrier B s) z (d • z) := by
      have hdpath := CarrierMonodromy.joinedIn_smul B.surface hc l (carrier B s) d hx
      rw [hd] at hdpath
      exact hy.trans hdpath.symm
    have hdK := CarrierMonodromy.mem_carrierDeckGroup_of_joinedIn B.surface hc l
      (carrier B s) z hz d hp
    have hdnative : (d : SL(2, ℝ)) ∈ (inheritedLift B hc l s z hz).group := by
      rw [inheritedLift_group_eq]
      exact ⟨d, hdK, rfl⟩
    exact (OrbitSurface.projection_eq_iff _ x y).mpr ⟨⟨d, hdnative⟩, hd⟩

theorem ambientMap_mem_carrier (p : quotientCarrier B hc l s z hz) :
    ambientMap B hc l s z hz p.val ∈ carrier B s := by
  obtain ⟨x, hx, he⟩ := p.property
  rw [← he, ambientMap_projection]
  exact hx.target_mem

def quotientCarrierMap : C(quotientCarrier B hc l s z hz, carrier B s) where
  toFun p := ⟨ambientMap B hc l s z hz p.val, ambientMap_mem_carrier B hc l s z hz p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (ambientMap B hc l s z hz).continuous.comp continuous_subtype_val

theorem quotientCarrierMap_injective : Function.Injective (quotientCarrierMap B hc l s z hz) := by
  intro p q he
  obtain ⟨x, hx, heX⟩ := p.property
  obtain ⟨y, hy, heY⟩ := q.property
  apply Subtype.ext
  rw [← heX, ← heY]
  apply (projection_eq_iff_on_pathCarrier B hc l s z hz x y hx hy).mpr
  have he' := congrArg Subtype.val he
  change ambientMap B hc l s z hz p.val = ambientMap B hc l s z hz q.val at he'
  rw [← heX, ← heY, ambientMap_projection, ambientMap_projection] at he'
  exact he'

/-- The actual finite physical graph supplies all paths needed for
surjectivity; no supporting core or RN deformation is assumed. -/
theorem quotientCarrierMap_surjective (N : EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace N.support] (hN : N.support = carrier B s) :
    Function.Surjective (quotientCarrierMap B hc l s z hz) := by
  let : _root_.Topology.CWComplex (univ : Set N.support) := networkCW N
  intro p
  have hzN : B.surface.project z ∈ N.support := hN.symm ▸ hz
  let pN : N.support := ⟨p.val, hN.symm ▸ p.property⟩
  obtain ⟨P⟩ := WP.Topology.FiniteGraphPI1.joined_of_cw_preconnected
    (⟨B.surface.project z, hzN⟩ : N.support) pN
  obtain ⟨w, F, hF⟩ := CarrierAxes.exists_carrier_path_lift B.surface hc l N.support z hzN pN P
  have hw : w ∈ CarrierHull.liftedPathCarrier B s z := by
    refine ⟨F, fun t => ?_⟩
    change B.surface.project (F t) ∈ carrier B s
    rw [hF t]
    exact hN ▸ (P t).property
  refine ⟨⟨OrbitSurface.projection (inheritedLift B hc l s z hz).group w, ⟨w, hw, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change B.surface.project w = p.val
  exact (congrArg B.surface.project F.target).symm.trans
    ((hF 1).trans (congrArg Subtype.val P.target))

theorem quotientCarrierMap_bijective (N : EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace N.support] (hN : N.support = carrier B s) :
    Function.Bijective (quotientCarrierMap B hc l s z hz) :=
  ⟨quotientCarrierMap_injective B hc l s z hz,
    quotientCarrierMap_surjective B hc l s z hz N hN⟩

end WP.V5.Stage1.CarrierNative

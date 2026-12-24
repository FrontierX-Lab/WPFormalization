import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Actual

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FGCore
open Set Metric WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open WP.Critical.ShortConfiguration

/-- A genuine local isometry on the COMPLETE actual subgroup quotient.
This own proof generalizes the existing finite-cut argument and uses only
the proved metric quotient-ball identities. No coarea/core premise. -/
theorem subgroup_inclusion_local_isometry (K Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology K] [IsCancelSMul K ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hK : K ≤ Δ) (p : OrbitSurface K) :
    ∃ r > 0, Isometry (fun q : ball p r => SubgroupLoops.inclusion K Δ hK q.val) := by
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective K p
  obtain ⟨a, ha, hiΔ⟩ := OrbitSurface.exists_ball_projection_isometry Δ x
  obtain ⟨b, hb, hiK⟩ := OrbitSurface.exists_ball_projection_isometry K x
  let r := min a b
  refine ⟨r, lt_min ha hb, Isometry.of_dist_eq ?_⟩
  rintro ⟨q, hq⟩ ⟨s, hs⟩
  obtain ⟨u, hu, heu⟩ := (OrbitSurface.image_ball_projection K x r).symm ▸ hq
  obtain ⟨v, hv, hev⟩ := (OrbitSurface.image_ball_projection K x r).symm ▸ hs
  change dist (SubgroupLoops.inclusion K Δ hK q) (SubgroupLoops.inclusion K Δ hK s) = dist q s
  rw [← heu, ← hev, SubgroupLoops.inclusion_projection, SubgroupLoops.inclusion_projection]
  exact (hiΔ.dist_eq ⟨u, ball_subset_ball (min_le_left a b) hu⟩
    ⟨v, ball_subset_ball (min_le_left a b) hv⟩).trans
    (hiK.dist_eq ⟨u, ball_subset_ball (min_le_right a b) hu⟩
      ⟨v, ball_subset_ball (min_le_right a b) hv⟩).symm

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
local instance : DiscreteTopology (CarrierNative.inheritedLift B hc l s z hz).group :=
  CarrierNative.inheritedLift_discrete B hc l s z hz
local instance : IsCancelSMul (CarrierNative.inheritedLift B hc l s z hz).group ℍ :=
  CarrierNative.inheritedLift_free B hc l s z hz

/-- The real complete-quotient map to the SAME original surface is locally
isometric. This proof is independent of the ordinary finite-type leaf. -/
theorem ambientMap_local_isometry (p : OrbitSurface (CarrierNative.inheritedLift B hc l s z hz).group) :
    ∃ r > 0, Isometry (fun q : ball p r => CarrierNative.ambientMap B hc l s z hz q.val) := by
  obtain ⟨r, hr, hi⟩ := subgroup_inclusion_local_isometry _ l.group
    (CarrierNative.inheritedLift_group_le B hc l s z hz) p
  exact ⟨r, hr, (CoherentLift.sourceIsometry B.surface hc l).isometry.comp hi⟩

variable (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬WP.External.ShortFillingGeometry.SimpleTrace B γ)

/-- Actual local-isometry clause on the actual quotient CORE point type.
No global metric preservation or interior injectivity is assumed. -/
theorem actualCoreToSource_local_isometry (p : (actualCoreSurface B hc l s z hz N hN hNon).Point) :
    ∃ r : ℝ, 0 < r ∧ WP.External.HyperbolicPacking.IsometryOn
      (actualCoreToSource B hc l s z hz N hN hNon) (ball p r) := by
  obtain ⟨r, hr, hi⟩ := ambientMap_local_isometry B hc l s z hz p.val
  refine ⟨r, hr, ?_⟩
  intro x hx y hy
  exact hi.dist_eq ⟨x.val, hx⟩ ⟨y.val, hy⟩

end WP.V5.Stage1.FGCore

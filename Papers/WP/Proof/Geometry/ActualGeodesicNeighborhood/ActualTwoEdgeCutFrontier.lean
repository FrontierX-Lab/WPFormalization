import Papers.WP.Proof.Geometry.ActualCompleteBorderedMatrixLift
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeActualRootEuler
import Papers.WP.Proof.Geometry.CarrierMonodromy.SubgroupCover
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy

/-! A two-edge spine with noncyclic monodromy forces an essential new
frontier in an original cut component of negative Euler characteristic at least two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.CyclicFaces
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.SourceLoops WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.StrongTrace

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]

local notation "π" => OrbitSurface.projection Γ
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics

/-- If a noncyclic two-edge graph has its compact collar in the original
complement, a higher Euler characteristic forces a genuinely new frontier. -/
theorem exists_actual_new_frontier_of_two_edge_spine
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (hs : ∀ c ∈ F, InjOn (π ∘ (Classes.representative Γ c).axis) (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (hEuler : 2 ≤ (OriginalBD.borderedGeometry Γ F z hz hFinite hs hd).negativeEuler)
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (hConn : IsPreconnected N.support) (hColl : SpineCollars D) (hEdges : Nat.card N.Edge ≤ 2)
    (hAway : D.region ⊆ (cutTrace Γ F)ᶜ) (hzN : π z ∈ N.support)
    (hNC : ¬ IsCyclic (subregionDeckGroup Γ N.support z hzN)) :
    let B := completeBorderedGeometry Γ hFinite
    let l := completeBorderedGeometry_originalMatrixLift Γ hFinite
    ∃ b ∈ essentialGeodesics B N D CY rfl (sourceLoopStraightening B rfl l),
      primitiveEquiv B.surface rfl B.curves l b ∉ F := by
  intro B l
  let : PreconnectedSpace N.support := isPreconnected_iff_preconnectedSpace.mp hConn
  have hzD : B.surface.project z ∈ D.region := interior_subset (D.support_interior hzN)
  let H := carrierSubgroup B.surface rfl l D.region z hzD
  have hLift : B.surface.project ⁻¹' D.region ⊆ cutOpen Γ F := by
    intro x hx
    exact hAway hx
  have hSub : H ≤ pieceGroup Γ F z :=
    carrierSubgroup_le_pieceGroup B.surface rfl l D.region z hzD F hLift
  have hSpine := carrierDeckGroup_eq_spine_of_fixed_homeomorph B.surface rfl l N D D.region
    (Homeomorph.refl D.region) (fun _ _ => rfl) z hzN hzD
  have hDeck :
      carrierDeckGroup B.surface rfl l N.support z hzN = subregionDeckGroup Γ N.support z hzN := by
    ext δ
    rw [mem_carrierDeckGroup_iff_joinedIn,mem_subregionDeckGroup_iff_joinedIn]
    rfl
  have hNon : ¬IsCyclic H := by
    unfold H carrierSubgroup
    rw [hSpine,hDeck]
    intro hC
    let S := subregionDeckGroup Γ N.support z hzN
    let e := Subgroup.equivMapOfInjective S Γ.subtype Γ.subtype_injective
    let : IsCyclic (S.map Γ.subtype) := hC
    exact hNC (isCyclic_of_injective e.toMonoidHom e.injective)
  by_contra! hOld
  have h := actual_refined_root_negativeEuler_add_one_le_spine_edges B rfl l N D CY z hzD
    hColl hzN hNon F hz hs hd hSub hOld
  change (OriginalBD.borderedGeometry Γ F z hz hFinite hs hd).negativeEuler + 1 ≤
    Nat.card N.Edge at h
  omega

end WP.Geometry.HyperbolicModel.FiniteCut

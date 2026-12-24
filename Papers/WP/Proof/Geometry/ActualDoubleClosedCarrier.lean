import Papers.WP.Proof.Geometry.ActualDoubleClosedMonodromy
import Papers.WP.Proof.Geometry.ActualCompleteBorderedMatrixLift
import Papers.WP.Proof.Geometry.CarrierMonodromy.NonloopGenerators
import Papers.WP.Proof.Critical.ShortConfigurationNetworkNonloop

/-! A genuine collared spine contained in a closed chamber of the exact
double has its original carrier within the chamber group. Two vertices
and three real edges give the sharp two-generator bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open CompleteFiniteType
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.CyclicFaces

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (C : Set ℍ) (hInv : Invariant Γ C) (hClosed : IsClosed C)
variable (hConv : GeodesicallyConvex C) (hGeo : LocallyGeodesicBoundary C)
variable (o : ℍ) (ho : o ∈ interior C)

local notation "E" => wallEvenSL Γ C o ho
local notation "πD" => OrbitSurface.projection E
local notation "ι" => wallLeftMap Γ C o ho

section

include hInv hClosed hConv hGeo

/-- The complete source's actual compact collar monodromy is carried by the
same original closed chamber and has at most two matrix generators. -/
theorem actual_double_closed_chamber_three_edge_carrier :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
    ∀ (hFinite : OrbitSurface.area E univ ≠ ⊤)
      (N : EmbeddedNetwork.{0,0} (OrbitSurface E)) (D : NeighborhoodData N),
      IsPreconnected N.support → N.vertices.card = 2 → Nat.card N.Edge = 3 →
      N.support ⊆ range ι → ∀ (z : ℍ), z ∈ C → ∀ hzN : πD z ∈ N.support,
        let B := completeBorderedGeometry E hFinite
        let l := completeBorderedGeometry_originalMatrixLift E hFinite
        let hzD : B.surface.project z ∈ D.region := interior_subset (D.support_interior hzN)
        let H := carrierSubgroup B.surface rfl l D.region z hzD
        H ≤ Γ ∧ ∃ t : Finset SL(2, ℝ), Subgroup.closure (t : Set SL(2, ℝ)) = H ∧ t.card ≤ 2 := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hInv hClosed hConv hGeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hInv hClosed hConv hGeo o ho
  intro hFinite N D hConn hV hE hU z hzC hzN B l hzD H
  let : PreconnectedSpace N.support := isPreconnected_iff_preconnectedSpace.mp hConn
  have hS := carrierDeckGroup_eq_spine_of_fixed_homeomorph B.surface rfl l N D D.region
    (Homeomorph.refl D.region) (fun _ _ => rfl) z hzN hzD
  have hDeck : carrierDeckGroup B.surface rfl l N.support z hzN =
      subregionDeckGroup E N.support z hzN := by
    ext δ
    rw [mem_carrierDeckGroup_iff_joinedIn,mem_subregionDeckGroup_iff_joinedIn]
    rfl
  have hIncl : H ≤ Γ := by
    change (carrierDeckGroup B.surface rfl l D.region z hzD).map l.group.subtype ≤ Γ
    rw [hS,hDeck]
    exact actual_double_closed_chamber_monodromy_le Γ C hInv hClosed hConv hGeo o ho
      N.support hU z hzC hzN
  obtain ⟨e,he⟩ := network_has_nonloop_edge_of_two_vertices N hV
  obtain ⟨t,ht,hCard⟩ := carrierSubgroup_generators_omit_nonloop B.surface rfl l N D z hzN hzD e he
  exact ⟨hIncl,t,ht,by omega⟩

end

end WP.Geometry.HyperbolicModel.ConvexDomain

import Papers.WP.Proof.Geometry.CarrierMonodromy.Image
import Papers.WP.Proof.Critical.ShortConfigurationNetworkCW
import Papers.WP.Proof.Topology.FiniteGraphFundamentalGroup

noncomputable section
universe u
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierMonodromy
open Set WP.External.HyperbolicPacking
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint

variable (S : QuotientSurface.{u}) (hc : S.domain = univ)
  (l : SL2Lift (sourceDeck S)) (N : EmbeddedNetwork.{u,0} S.Point)
  [PreconnectedSpace N.support]

local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete S l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free S l

/-- A bounded actual generator set in the SAME actual deck group, obtained
from the actual graph fundamental group and actual based monodromy.
No RN, supporting-piece creator or desired rank bound is a premise. -/
theorem carrierDeckGroup_generators (z : ℍ) (hz : S.project z ∈ N.support) :
    ∃ s : Finset l.group,
      Subgroup.closure (s : Set l.group) = carrierDeckGroup S hc l N.support z hz ∧
      s.card ≤ Nat.card N.Edge := by
  classical
  let p : N.support := ⟨S.project z, hz⟩
  obtain ⟨s, hs, hcard⟩ := WP.Topology.FiniteGraphPI1.classics.generators N.support (networkCW N)
    (networkCW_finite N) (fun n hn => networkCW_high_cells_empty N n hn) inferInstance p
  let f := carrierMonodromy S hc l N.support z hz
  let t := s.image f
  have ht : Subgroup.closure (t : Set l.groupᵐᵒᵖ) = f.range := by
    rw [show (t : Set l.groupᵐᵒᵖ) = f '' (s : Set (FundamentalGroup N.support p))
      from Finset.coe_image]
    rw [← MonoidHom.map_closure, hs, ← MonoidHom.range_eq_map]
  have hset : MulOpposite.op ⁻¹' (t : Set l.groupᵐᵒᵖ) =
      (t.image MulOpposite.unop : Set l.group) := by
    ext g
    change MulOpposite.op g ∈ t ↔ g ∈ t.image MulOpposite.unop
    constructor
    · intro hg
      exact Finset.mem_image.mpr ⟨MulOpposite.op g, hg, rfl⟩
    · rintro hg
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hg
      have he' : a = MulOpposite.op g := MulOpposite.unop_injective he
      exact he' ▸ ha
  have hu := congrArg Subgroup.unop ht
  rw [Subgroup.unop_closure, hset] at hu
  exact ⟨t.image MulOpposite.unop, hu,
    Finset.card_image_le.trans (Finset.card_image_le.trans
      (hcard.trans_eq (networkCW_one_cells_card N)))⟩

/-- Finite generation of the actual carrier image subgroup itself. -/
theorem carrierDeckGroup_finitelyGenerated (z : ℍ) (hz : S.project z ∈ N.support) :
    (carrierDeckGroup S hc l N.support z hz).FG := by
  obtain ⟨s, hs, _⟩ := carrierDeckGroup_generators S hc l N z hz
  exact ⟨s, hs⟩

end WP.V5.Stage1.CarrierMonodromy

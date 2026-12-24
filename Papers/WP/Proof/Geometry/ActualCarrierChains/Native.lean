import Papers.WP.Proof.Geometry.ActualCarrierChains.Topology
import Papers.WP.Proof.Geometry.ActualCarrierWall.Lines

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierChains
open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ)) (z : ℍ)

/-- The literal actual full lift lines in this SAME actual path component. -/
def pathComponentLines : Set (Set ℍ) :=
  {L | L ∈ liftLines Γ F ∧ L ⊆ pathComponentIn (upstairsCut Γ F) z}

omit [DiscreteTopology Γ] in
theorem pathComponentLines_are_lines (L : Set ℍ) (hL : L ∈ pathComponentLines Γ F z) :
    ∃ a : ℝ → ℍ, Isometry a ∧ range a = L := by
  obtain ⟨c, _, γ, he⟩ := hL.1
  exact ⟨conjugateAxis (liftFrame Γ c γ), isometry_conjugateAxis _,
    (axisLift_eq_normalized Γ c γ).symm.trans he.symm⟩

omit [DiscreteTopology Γ] in
theorem pathComponentLines_union :
    (⋃ L : pathComponentLines Γ F z, (L.val : Set ℍ)) = pathComponentIn (upstairsCut Γ F) z := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨L, hxL⟩ := mem_iUnion.mp hx
    exact L.property.2 hxL
  · intro x hx
    have hxcut := hx.target_mem
    rw [upstairsCut_eq_union] at hxcut
    obtain ⟨L, hL, hxL⟩ := mem_iUnion₂.mp hxcut
    exact mem_iUnion.mpr ⟨⟨L, hL, CarrierWall.line_subset_pathComponent Γ F z x hx L hL hxL⟩, hxL⟩

theorem pathComponentLines_locallyFinite :
    LocallyFinite (fun L : pathComponentLines Γ F z => (L.val : Set ℍ)) := by
  let e : pathComponentLines Γ F z → liftLines Γ F := fun L => ⟨L.val, L.property.1⟩
  have he : Function.Injective e := fun a b h => Subtype.ext (congrArg (fun L : liftLines Γ F => (L : Set ℍ)) h)
  exact (liftLines_locallyFinite Γ F).comp_injective he

/-- Actual finite intersection chains are PROVED, replacing the need for
an ordinary lift-component dictionary admission in this native application. -/
theorem pathComponentLines_intersection_connected (hz : z ∈ upstairsCut Γ F) :
    ∀ L ∈ pathComponentLines Γ F z, ∀ K ∈ pathComponentLines Γ F z,
      Relation.ReflTransGen
        (fun L K => L ∈ pathComponentLines Γ F z ∧ K ∈ pathComponentLines Γ F z ∧ (L ∩ K).Nonempty) L K := by
  have hclosed (L : pathComponentLines Γ F z) : IsClosed (L.val : Set ℍ) := by
    obtain ⟨c, _, γ, he⟩ := L.property.1
    rw [he]
    exact axisLift_closed Γ c γ
  have hne (L : pathComponentLines Γ F z) : (L.val : Set ℍ).Nonempty := by
    obtain ⟨c, _, γ, he⟩ := L.property.1
    rw [he, axisLift_eq_normalized]
    exact range_nonempty _
  have hconn : IsPreconnected (⋃ L : pathComponentLines Γ F z, (L.val : Set ℍ)) := by
    rw [pathComponentLines_union]
    exact (isPathConnected_pathComponentIn hz).isConnected.isPreconnected
  intro L hL K hK
  have hchain := finite_intersection_chains_of_locallyFinite_closed
    (fun L : pathComponentLines Γ F z => (L.val : Set ℍ))
    (pathComponentLines_locallyFinite Γ F z) hclosed hne hconn ⟨L, hL⟩ ⟨K, hK⟩
  exact Relation.ReflTransGen.lift (fun L : pathComponentLines Γ F z => (L.val : Set ℍ))
    (fun A B h => ⟨A.property, B.property, h⟩) _ _ hchain

end WP.V5.Stage1.CarrierChains

import Papers.WP.Proof.Geometry.OriginalMarkedCut.Pants
import Papers.WP.Proof.Critical.ShortConfigurationRecordingRegionIdentification

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.OriginalMarkedCut
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable {k n : ℕ} (κ : Fin k→Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀i,Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (β : Fin n≃ParabolicCuspClass l.group)
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "E" => CoherentLift.sourceIsometry B.surface hc l

local notation "D" => cutData B hc l κ hi hs hd β
local notation "P" a:max => pieceAt B hc l κ hi hs hd β a

/-- Produce the unique TRUE original-source component from its complete
physical frontier. No same-image selected component is a supplied field. -/
theorem exists_unique_piece_of_frontier (U : Set B.surface.Point)
    (hU : IsOpen U) (hpre : IsPreconnected U) (hne : U.Nonempty)
    (hsub : U⊆sourceComplement B hc l κ)
    (hfront : frontier U⊆⋃i,B.curves.trace (sourceCurve B hc l κ i)) :
    ∃!a : Fin (D).components,U=(P a).point '' intrinsicInterior (P a).model := by
  obtain ⟨q,hq,_hunique⟩ := WP.Critical.ShortConfiguration.preconnected_unique_component
    (sourceComplement B hc l κ) U hne hpre hsub
  let a := sourceComponentIndex B hc l κ hi hs hd β q
  have hUP : U⊆(P a).point '' intrinsicInterior (P a).model := by
    intro p hp
    rw [pieceAt_image]
    exact ⟨hsub hp,congrArg (sourceComponentIndex B hc l κ hi hs hd β) (hq p hp)⟩
  have heq : U=(P a).point '' intrinsicInterior (P a).model := by
    apply Set.Subset.antisymm hUP
    apply WP.Critical.ShortConfiguration.preconnected_subset_open_of_frontier_avoid U _ hU (P a).image_connected
    · apply Set.disjoint_left.mpr
      intro p hp hf
      obtain ⟨e,he⟩ := Set.mem_iUnion.mp (hfront hf)
      have hcP : p∈sourceComplement B hc l κ := (pieceAt_image B hc l κ hi hs hd β a ▸ hp).choose
      exact hcP e he
    · obtain ⟨p,hp⟩ := hne
      exact ⟨p,hUP hp,hp⟩
  refine ⟨a,heq,?_⟩
  intro d hEq
  obtain ⟨p,hp⟩ := hne
  have hpD := hEq ▸ hp
  obtain ⟨hpc,hidx⟩ := pieceAt_image B hc l κ hi hs hd β d ▸ hpD
  exact hidx.symm.trans (congrArg (sourceComponentIndex B hc l κ hi hs hd β) (hq p hp))

end WP.V5.Stage1.OriginalMarkedCut

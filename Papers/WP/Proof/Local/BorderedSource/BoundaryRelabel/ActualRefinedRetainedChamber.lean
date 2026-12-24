import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRefinedCutRepresentatives

/-! The canonical actual representatives of a refined cut preserve the
original retained coarse component, including its chosen base point. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {k m : ℕ} (κ : Fin k → Classes.Primitive l.group) (κ' : Fin m → Classes.Primitive l.group)
  (ι : Fin k → Fin m) (hι : κ' ∘ ι = κ)

local notation "K" => orderedCut l.group κ
local notation "A" => (nativeReferencePSLAxis Γ.val l ∘ κ' ∘ ι)

include hι in
/-- The selected original native chamber is the same upstairs component
and the same actual PSL subgroup after passing to its retained subfamily. -/
theorem original_refined_cut_retained_chamber
    (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group K) :
    ∃ v : Vertex Γ.val A,
      z ∈ componentRegion Γ.val A v ∧
      cutComponent l.group K z = componentRegion Γ.val A v ∧
      Deck (cutSurface Γ.val l K z) = Deck (componentSurface Γ.val A v) := by
  have hK : prescribedNativeTuple Γ.val l A = κ := by
    rw [hι,prescribedNativeTuple_nativeReferencePSLAxis]
  have hOpen := prescribedNativeTuple_cutOpen Γ.val l A
  rw [hK] at hOpen
  let v : Vertex Γ.val A := ConnectedComponents.mk (⟨z,hOpen ▸ hz⟩ : CutPoint Γ.val A)
  have hv : z ∈ componentRegion Γ.val A v := ⟨_,rfl⟩
  have hR := prescribedNativeTuple_chamber_eq Γ.val l A v hv
  have hG := prescribedNativeTuple_cutSurface_group Γ.val l A v hv
  rw [hK] at hR hG
  exact ⟨v,hv,hR,hG⟩

#print axioms original_refined_cut_retained_chamber

end WP.V5.BoundaryRelabelProposal

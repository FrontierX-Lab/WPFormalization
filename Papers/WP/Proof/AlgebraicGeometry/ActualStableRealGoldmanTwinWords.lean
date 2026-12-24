import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGoldmanTwinCollapse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGoldmanTwinNative

/-! Fixed adjacent-chamber words for simultaneous physical twist readings. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal.GoldmanTwins

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.CutTree
open WP.V5.Local.MarkedReference WP.V5.Local.WordMinimum
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut ConvexDomain
open WP.Geometry.HyperbolicCusps WP.External.HyperbolicPacking

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g)

local notation "Γ" => R.val
local notation "A" => E.axis
local notation "I" => Fin (pantsDimension g n)


/-- Choose opposite noncommuting markers which lie with the waist inside
one and the same translated physical side at each other cut. -/
theorem words (j : I) :
    ∃ v w : Deck Γ, v ∈ FN.componentStabilizer (A j) (E.sides j).left ∧
      w ∈ FN.componentStabilizer (A j) (E.sides j).right ∧
      ¬ Commute (A j).deck v ∧ ¬ Commute (A j).deck w ∧
      ∀ i, i ≠ j → ∃ γ : Deck Γ,
        (∀ u ∈ ({(A j).deck,v,w} : Set (Deck Γ)),
          γ*u*γ⁻¹ ∈ FN.componentStabilizer (A i) (E.sides i).left) ∨
        (∀ u ∈ ({(A j).deck,v,w} : Set (Deck Γ)),
          γ*u*γ⁻¹ ∈ FN.componentStabilizer (A i) (E.sides i).right) := by
  let l := classicalLift (Deck Γ) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) R.val.property.2
  let B := orderedLiftedWall Γ A j 1
  let κ := prescribedNativeTuple Γ l A
  let F := orderedCut l.group κ
  have hS : IsSimpleCut Γ A := ⟨E.simple,E.disjoint⟩
  have hκ := prescribedNativeTuple_simple_disjoint Γ l A hS
  obtain ⟨x,y,hxy,⟨z,hz,_⟩,⟨t,ht,_⟩,hx,hy,_⟩ := wall_two_chambers Γ A hS B
  obtain ⟨hz₀,hzF,hzS⟩ := inside E l x hz
  obtain ⟨ht₀,htF,htS⟩ := inside E l y ht
  obtain ⟨d,hd⟩ := exists_original_native_axisLift_eq_ordered Γ l A j 1
  have hB : B.val = axisWall (A j) := by
    simp [B,orderedLiftedWall,axisWall]
  have hWall : axisLift l.group (κ j) d = axisWall (A j) := hd.trans hB
  have hLine : (axisLift l.group (κ j) d).Nonempty := by
    rw [hWall]
    exact range_nonempty _
  have hL : axisLift l.group (κ j) d ⊆ frontier (pieceDomain l.group F z) := by
    rw [hd,hzF]
    exact hx
  have hR : axisLift l.group (κ j) d ⊆ frontier (pieceDomain l.group F t) := by
    rw [hd,htF]
    exact hy
  obtain ⟨u,hu,hnu⟩ := choose_word E l j z hz₀ (hLine.mono hL)
  obtain ⟨v,hv,hnv⟩ := choose_word E l j t ht₀ (hLine.mono hR)
  have hNe : FiniteCut.cutComponent l.group F z ≠ FiniteCut.cutComponent l.group F t := by
    rw [prescribedNativeTuple_chamber_eq Γ l A x hz,prescribedNativeTuple_chamber_eq Γ l A y ht]
    intro h
    have hz' : z ∈ CutTree.componentRegion Γ A y := h ▸ hz
    exact hxy (hz.2.symm.trans hz'.2)
  let π := OrbitSurface.projection l.group
  have hTrace : Classes.trace l.group (κ j) = π '' range (A j).axis :=
    (projection_axisLift l.group (κ j) d).symm.trans (congrArg (fun s : Set ℍ => π '' s) hWall)
  have hSides := fine_native_opposite_stabilizers_mem_physical_sides_at_lift Γ l
    (A j) (E.sides j) F (κ j) (orderedCutEquiv l.group κ hκ.1 j).property hTrace d hWall
    (orderedCut_simple l.group κ hκ.2.1) (orderedCut_disjoint l.group κ hκ.2.2)
    z t hz₀ ht₀ hL hR hNe u v hu hv
  rcases hSides with ⟨huL,hvR⟩ | ⟨huR,hvL⟩
  · exact ⟨_,_,huL,hvR,hnu,hnv,collapse E j hxy hx hy (hzS u hu) (htS v hv)⟩
  · exact ⟨_,_,hvL,huR,hnv,hnu,collapse E j hxy.symm hy hx (htS v hv) (hzS u hu)⟩

end WP.V5.BoundaryRelabelProposal.GoldmanTwins

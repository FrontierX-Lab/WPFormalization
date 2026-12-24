import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineEdgeReplacementTracer
import Papers.WP.Proof.Geometry.ActualSelectedPieceNoncyclic
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeSidesBetween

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


/-- A whole collection of elements fixing one singleton-cut vertex is simultaneously
conjugate inside a single specified side group. -/
theorem from_vertex (i : I) (v : Vertex Γ (fun _ : Fin 1 => A i))
    (S : Set (Deck Γ)) (hS : ∀ u ∈ S, u • v = v) :
    ∃ γ : Deck Γ, (∀ u ∈ S, γ*u*γ⁻¹ ∈ FN.componentStabilizer (A i) (E.sides i).left) ∨
      (∀ u ∈ S, γ*u*γ⁻¹ ∈ FN.componentStabilizer (A i) (E.sides i).right) := by
  obtain ⟨_, _, _, _, hOrbits, _, _⟩ :=
    actual_single_cuff_tree_readout Γ (A i) (E.sides i) (E.simple i)
  rcases hOrbits v with ⟨c,hc⟩ | ⟨c,hc⟩
  · refine ⟨c⁻¹,Or.inl ?_⟩
    intro u hu
    rw [inv_inv,←actualSingleCutComponentEquiv_stabilizer Γ (A i) (E.sides i).left]
    change (c⁻¹*u*c) • actualSingleCutComponentEquiv Γ (A i) (E.sides i).left = _
    rw [mul_smul,mul_smul,hc,hS u hu,←hc,inv_smul_smul]
  · refine ⟨c⁻¹,Or.inr ?_⟩
    intro u hu
    rw [inv_inv,←actualSingleCutComponentEquiv_stabilizer Γ (A i) (E.sides i).right]
    change (c⁻¹*u*c) • actualSingleCutComponentEquiv Γ (A i) (E.sides i).right = _
    rw [mul_smul,mul_smul,hc,hS u hu,←hc,inv_smul_smul]

/-- The generator and both adjacent full chamber groups survive in one side
of the complementary single cut, with a common conjugator. -/
theorem collapse (j : I) {x y : Vertex Γ A} (hxy : x ≠ y)
    (hx : (orderedLiftedWall Γ A j 1).val ⊆ frontier (CutTree.componentRegion Γ A x))
    (hy : (orderedLiftedWall Γ A j 1).val ⊆ frontier (CutTree.componentRegion Γ A y))
    {v w : Deck Γ} (hv : v ∈ CutTree.componentStabilizer Γ A x)
    (hw : w ∈ CutTree.componentStabilizer Γ A y) (i : I) (hi : i ≠ j) :
    ∃ γ : Deck Γ,
      (∀ u ∈ ({(A j).deck,v,w} : Set (Deck Γ)),
        γ*u*γ⁻¹ ∈ FN.componentStabilizer (A i) (E.sides i).left) ∨
      (∀ u ∈ ({(A j).deck,v,w} : Set (Deck Γ)),
        γ*u*γ⁻¹ ∈ FN.componentStabilizer (A i) (E.sides i).right) := by
  let C := original_singleton_cut_collapse Γ A i
  let B := orderedLiftedWall Γ A j 1
  have hS : IsSimpleCut Γ A := ⟨E.simple,E.disjoint⟩
  have hC : C x = C y :=
    (original_singleton_cut_collapse_shared_wall Γ A i hS hxy B hx hy j 1 rfl).1 hi.symm
  have hMem : (A j).deck ∈ CutTree.wallStabilizer Γ A B := by
    simpa only [one_mul,inv_one,mul_one] using
      primitive_lift_generator_mem_wallStabilizer Γ A B j 1 rfl
  have hWall : (A j).deck • x = x :=
    wallStabilizer_fixes_chamber Γ A hS B (A j).deck hMem x hx
  have hFix (a : Deck Γ) (t : Vertex Γ A) (ht : a • t = t) : a • C t = C t :=
    (original_singleton_cut_collapse_equivariant Γ A i a t).symm.trans (congrArg C ht)
  apply from_vertex E i (C x)
  intro u hu
  rcases hu with rfl | rfl | rfl
  · exact hFix _ _ hWall
  · exact hFix _ _ hv
  · rw [hC]
    exact hFix _ _ hw

end WP.V5.BoundaryRelabelProposal.GoldmanTwins

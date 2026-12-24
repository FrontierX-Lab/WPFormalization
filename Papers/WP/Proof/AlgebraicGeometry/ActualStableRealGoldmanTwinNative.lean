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

variable (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Δ" => l.group
local notation "κ" => prescribedNativeTuple Γ l A
local notation "F" => orderedCut Δ κ


/-- Every actual chamber at the cuff contains a non-cuff word. -/
theorem choose_word (j : I) (z : ℍ) (hz : z ∈ FiniteCut.cutOpen Δ F)
    (hFront : (frontier (pieceDomain Δ F z)).Nonempty) :
    ∃ u ∈ pieceStabilizer Δ F z, ¬ Commute (A j).deck (l.equivalence u) := by
  have hArea : OrbitSurface.area Δ univ = area Γ univ := by
    simpa using (WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Γ l).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
  have hκ := prescribedNativeTuple_simple_disjoint Γ l A ⟨E.simple,E.disjoint⟩
  have hNC := selected_piece_not_isCyclic_of_finite_area_boundary Δ F
    (orderedCut_simple Δ κ hκ.2.1) (orderedCut_disjoint Δ κ hκ.2.2)
    z hz (hArea.trans_ne R.property.2) hFront
  let q := nativePrimitiveAxis Γ l (A j)
  let b := (deckEquiv Δ).symm q.deck
  by_contra! hAll
  apply hNC
  have hSub : pieceGroup Δ F z ≤ Subgroup.zpowers (b : SL(2,ℝ)) := by
    rintro d ⟨u,hu,rfl⟩
    have hb : u ∈ Subgroup.zpowers b := by
      by_contra h
      exact original_physical_axis_not_commute_of_native_noncuff_power Γ l (A j)
        (E.sides j) q rfl u h (hAll u hu)
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    rw [map_zpow]
    exact Subgroup.zpow_mem_zpowers _ _
  exact Subgroup.isCyclic_of_le hSub

theorem inside (x : Vertex Γ A) {z : ℍ} (hx : z ∈ CutTree.componentRegion Γ A x) :
    z ∈ FiniteCut.cutOpen Δ F ∧
    frontier (pieceDomain Δ F z) = frontier (CutTree.componentRegion Γ A x) ∧
    ∀ u ∈ pieceStabilizer Δ F z, l.equivalence u ∈ CutTree.componentStabilizer Γ A x := by
  have hz : z ∈ FiniteCut.cutOpen Δ F := by
    rw [prescribedNativeTuple_cutOpen]
    exact hx.1
  have hRegion := prescribedNativeTuple_chamber_eq Γ l A x hx
  refine ⟨hz,?_,?_⟩
  · rw [frontier,frontier,(pieceDomain_closed Δ F z).closure_eq,
      pieceDomain_interior_eq_component Δ F z hz,(componentRegion_isOpen Γ A x).interior_eq,
      pieceDomain,hRegion]
  · intro d hd
    rw [mem_componentStabilizer_iff_region]
    have hAct (w : ℍ) : (l.equivalence d : PSL2) • w = (d : SL(2,ℝ)) • w :=
      lift_action (Deck Γ) l d w
    change (fun w : ℍ => (d : SL(2,ℝ)) • w) '' FiniteCut.cutComponent Δ F z =
      FiniteCut.cutComponent Δ F z at hd
    simpa only [hAct,←hRegion] using hd

end WP.V5.BoundaryRelabelProposal.GoldmanTwins

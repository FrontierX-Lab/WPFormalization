import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativePhysicalAdjacentSides

/-! Two different actual fine chambers on the same original cut lift
map to opposite physical PSL twist sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicGaussBonnet
open WP.V5.CutFillingNonsimple

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

omit [DiscreteTopology l.group] in
private theorem native_wall_sign_constant_on_component
    (F : Finset (Classes.Primitive l.group)) (z w : ℍ)
    (hz : z ∈ cutOpen l.group F) (hw : w ∈ cutComponent l.group F z)
    (c : Classes.Primitive l.group) (hc : c ∈ F) (b : l.group) :
    cutLiftSide l.group z c b = cutLiftSide l.group w c b := by
  let H := boundaryAxisAffine (liftFrame l.group c b)
  have hh := component_oriented_strict l.group F z hz c hc b w hw
  change centerOrientedAffine H (klein z) (klein w) < 0 at hh
  change decide (H (klein z) < 0) = decide (H (klein w) < 0)
  apply decide_eq_decide.mpr
  by_cases hn : H (klein z) < 0
  · have hneg : H (klein w) < 0 := by simpa only [centerOrientedAffine,hn,ite_true] using hh
    exact iff_of_true hn hneg
  · have hpos : 0 < H (klein w) := by
      simpa only [centerOrientedAffine,hn,ite_false,ContinuousAffineMap.neg_apply,neg_lt_zero] using hh
    exact iff_of_false hn (not_lt_of_gt hpos)

/-- Two different native fine chambers incident to the chosen real cuff
belong to different physical PSL sides. Both deck words are read in the
actual twist component stabilizers at their original lifts. -/
theorem fine_native_opposite_stabilizers_mem_physical_sides_at_lift
    (a : PSLAxis Γ) (D : CutSides a)
    (F : Finset (Classes.Primitive l.group)) (c : Classes.Primitive l.group) (hcF : c ∈ F)
    (hc : Classes.trace l.group c = π '' range a.axis)
    (γ : l.group) (hWall : axisLift l.group c γ = axisWall a)
    (hs : ∀ u ∈ F, InjOn (π ∘ (Classes.representative l.group u).axis)
      (Ico 0 (Classes.length l.group u)))
    (hd : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (Classes.trace l.group u) (Classes.trace l.group v))
    (z w : ℍ) (hz : z ∈ cutOpen l.group F) (hw : w ∈ cutOpen l.group F)
    (hLz : axisLift l.group c γ ⊆ frontier (pieceDomain l.group F z))
    (hLw : axisLift l.group c γ ⊆ frontier (pieceDomain l.group F w))
    (hDifferent : cutComponent l.group F z ≠ cutComponent l.group F w)
    (g h : l.group) (hg : g ∈ pieceStabilizer l.group F z) (hh : h ∈ pieceStabilizer l.group F w) :
    (l.equivalence g ∈ componentStabilizer a D.left ∧
      l.equivalence h ∈ componentStabilizer a D.right) ∨
    (l.equivalence g ∈ componentStabilizer a D.right ∧
      l.equivalence h ∈ componentStabilizer a D.left) := by
  classical
  have hS : ({c} : Finset (Classes.Primitive l.group)) ⊆ F := Finset.singleton_subset_iff.mpr hcF
  have hzC := cutOpen_antitone l.group hS hz
  have hwC := cutOpen_antitone l.group hS hw
  have hNot (v : CutComponent a) (hzV : z ∈ componentRegion a v) (hwV : w ∈ componentRegion a v) :
      False := by
    have he := singleton_native_chamber_eq_physical_side Γ l a c hc v z hzV
    have hwZ : w ∈ cutComponent l.group {c} z := he.symm ▸ hwV
    have hSign := native_wall_sign_constant_on_component Γ l {c} z w hzC hwZ c
      (Finset.mem_singleton_self c) γ
    exact hDifferent (native_components_eq_of_shared_wall_same_side l.group F hs hd z w hz hw
      c hcF γ hLz hLw hSign)
  have hgz := fine_native_incident_stabilizer_in_physical_side_at_lift Γ l a D F c hcF hc γ hWall
    (hs c hcF) z hz hLz g hg
  have hhw := fine_native_incident_stabilizer_in_physical_side_at_lift Γ l a D F c hcF hc γ hWall
    (hs c hcF) w hw hLw h hh
  rcases hgz with ⟨hzL,hgL⟩ | ⟨hzR,hgR⟩ <;>
    rcases hhw with ⟨hwL,hhL⟩ | ⟨hwR,hhR⟩
  · exact (hNot D.left hzL hwL).elim
  · exact Or.inl ⟨hgL,hhR⟩
  · exact Or.inr ⟨hgR,hhL⟩
  · exact (hNot D.right hzR hwR).elim

theorem fine_native_opposite_stabilizers_mem_physical_sides
    (a : PSLAxis Γ) (D : CutSides a)
    (F : Finset (Classes.Primitive l.group)) (c : Classes.Primitive l.group) (hcF : c ∈ F)
    (hc : Classes.trace l.group c = π '' range a.axis)
    (hWall : axisLift l.group c 1 = axisWall a)
    (hs : ∀ u ∈ F, InjOn (π ∘ (Classes.representative l.group u).axis)
      (Ico 0 (Classes.length l.group u)))
    (hd : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → Disjoint (Classes.trace l.group u) (Classes.trace l.group v))
    (z w : ℍ) (hz : z ∈ cutOpen l.group F) (hw : w ∈ cutOpen l.group F)
    (hLz : axisLift l.group c 1 ⊆ frontier (pieceDomain l.group F z))
    (hLw : axisLift l.group c 1 ⊆ frontier (pieceDomain l.group F w))
    (hDifferent : cutComponent l.group F z ≠ cutComponent l.group F w)
    (g h : l.group) (hg : g ∈ pieceStabilizer l.group F z) (hh : h ∈ pieceStabilizer l.group F w) :
    (l.equivalence g ∈ componentStabilizer a D.left ∧
      l.equivalence h ∈ componentStabilizer a D.right) ∨
    (l.equivalence g ∈ componentStabilizer a D.right ∧
      l.equivalence h ∈ componentStabilizer a D.left) :=
  fine_native_opposite_stabilizers_mem_physical_sides_at_lift Γ l a D F c hcF hc 1
    hWall hs hd z w hz hw hLz hLw hDifferent g h hg hh

#print axioms fine_native_opposite_stabilizers_mem_physical_sides_at_lift
#print axioms fine_native_opposite_stabilizers_mem_physical_sides

end WP.V5.BoundaryRelabelProposal

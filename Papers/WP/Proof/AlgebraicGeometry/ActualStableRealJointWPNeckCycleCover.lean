import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortFree

/-! The genuine marking projection is a covering on the short pair locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Drop.Cycles
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ h
local notation "P₀" => actualWPPeripheral g (n+1) h₁
local notation "R₀" => actualWPReference g (n+1) h₁
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)

local notation "π₀" => forgetMarking (P₀) 0
local notation "Q₀" t:max => pairTurn h₁ 0 (Fin.succ t)
local notation "S₀" t:max =>
  Set.ofPred (fun y : U₀ => pairMoment 0 (Fin.succ t) y < turnRadius ^ 2 / 2)


theorem marked_cover (t : Fin n) : IsCoveringMapOn π₀ (S₀ t) := by
  let F := actualWPStableFN g (n+1) h₁ 0 (fun _ => le_rfl)
  let _ := (C₀).action
  let _ : ProperlyDiscontinuousSMul (B₀) (X₀) :=
    actual_fixed_bordered_marking_properlyDiscontinuous F (M₀) (fun _ => le_rfl)
  let _ : LocallyCompactSpace (PositiveFNDomain g (n+1)) :=
    (fnPositiveCone_open g (n+1)).locallyCompactSpace
  let _ : LocallyCompactSpace (X₀) := F.chart.isOpenEmbedding.locallyCompactSpace
  let _ : T2Space (X₀) := F.chart.isEmbedding.t2Space
  let _ : ContinuousConstSMul (B₀) (X₀) := ⟨(C₀).continuous⟩
  have ho : _root_.Topology.IsQuotientMap π₀ := by
    refine (isOpenMap_forgetMarking C₀).isQuotientMap (continuous_forgetMarking _ _) ?_
    intro y
    obtain ⟨r,rfl⟩ := Quot.exists_rep y
    exact ⟨toMarkedClass r,rfl⟩
  have he : ∀ {x y : X₀}, π₀ x = π₀ y ↔ x ∈ MulAction.orbit (B₀) y := by
    intro x y
    exact eq_comm.trans ((C₀).orbit_fibres y x)
  have hc := ho.isCoveringMapOn_of_properlyDiscontinuousSMul he
  intro y hy
  apply hc y
  obtain ⟨r,rfl⟩ := Quot.exists_rep y
  have := short_free h r 0 t.succ hy C₀
  refine ⟨toMarkedClass r,?_,rfl⟩
  change actualStabilizer (P₀) 0 C₀ (toMarkedClass r) = ⊥
  exact eq_bot_iff.mpr fun b hb => Subgroup.mem_bot.mpr <|
    congrArg Subtype.val (Subsingleton.elim (⟨b,hb⟩ :
      actualStabilizer (P₀) 0 C₀ (toMarkedClass r)) 1)

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

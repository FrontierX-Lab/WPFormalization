import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistCircle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanOrientedShores

/-! Straightening the physical waist takes both side groups and the letter coset in order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
variable {g n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D E : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "I₀" => Fin d₀

open scoped Pointwise
local notation "S" i:max => ReferencePants.sides D i
local notation "T" j:max => ReferencePants.sides E j

theorem waist_shores (j i : I₀)
    (e : MulAut Word) (he : GeometricMarkingChange P e)
    (ht : (D.axis i).deck = e (E.axis j).deck) :
    (∀ a ∈ FN.componentStabilizer (E.axis j) (T j).left,
      e a ∈ FN.componentStabilizer (D.axis i) (S i).left) ∧
    (∀ a ∈ FN.componentStabilizer (E.axis j) (T j).right,
      e a ∈ FN.componentStabilizer (D.axis i) (S i).right) ∧
    (∀ a : Word, a • FN.componentRegion (E.axis j) (T j).left =
        FN.componentRegion (E.axis j) (T j).right ↔
      e a • FN.componentRegion (D.axis i) (S i).left =
        FN.componentRegion (D.axis i) (S i).right) := by
  obtain ⟨H,hH,hA⟩ := he.2
  obtain ⟨I,hI,hL,hR⟩ := Shore.straightened_shores (E.axis j) (D.axis i) (T j) (S i)
    (E.simple j) (D.simple i) e ht G.property.2 H hH hA
  let J := actualSingleCutComponentEquiv G.val (E.axis j)
  let K := actualSingleCutComponentEquiv G.val (D.axis i)
  have hmove (a : Word) (b c : FN.CutComponent (E.axis j))
      (d f : FN.CutComponent (D.axis i)) (hb : I (J b) = K d) (hc : I (J c) = K f) :
      a • FN.componentRegion (E.axis j) b = FN.componentRegion (E.axis j) c ↔
        e a • FN.componentRegion (D.axis i) d = FN.componentRegion (D.axis i) f := by
    change (fun z : ℍ => (a : PSL2) • z) '' _ = _ ↔
      (fun z : ℍ => (e a : PSL2) • z) '' _ = _
    rw [← actualSingleCutComponentEquiv_region,← actualSingleCutComponentEquiv_region,
      ← actualSingleCutComponentEquiv_region,← actualSingleCutComponentEquiv_region,
      ← CutTree.componentRegion_move,← CutTree.componentRegion_move,
      (CutTree.componentRegion_injective _ _).eq_iff,
      (CutTree.componentRegion_injective _ _).eq_iff]
    rw [← I.injective.eq_iff,hI]
    unfold J K at hb hc
    rw [hb,hc]
  exact ⟨fun a ha => (hmove a _ _ _ _ hL hL).mp ha,
    fun a ha => (hmove a _ _ _ _ hR hR).mp ha,fun a => hmove a _ _ _ _ hL hR⟩

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

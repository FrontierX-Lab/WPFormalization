import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseReindex

/-! The normalized one-form and curvature from the locally finite phase atlas. -/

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


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy


namespace TurnAtlas

variable {h} (T : TurnAtlas h p q)
local notation "d" => WP.dimension g n
local notation "I" => TurnAtlas.Index T
variable {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {x : RealModel (WP.dimension g n)}
variable {m' : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}

theorem unique_fields (hm : Represented m x) (hm' : Represented m' x)
    (ha : Active h p q (m x)) (ha' : Active h p q (m' x))
    (ho : ∀ᶠ y in 𝓝 x, forgetMarking (P₀) 0 (m y) = forgetMarking (P₀) 0 (m' y)) :
    T.angular m x = T.angular m' x ∧ T.horizontalForm m x = T.horizontalForm m' x := by
  let F := actualWPStableFN g n h 0 (fun _ => le_rfl)
  have : T2Space (X₀) := F.chart.isEmbedding.t2Space
  let _ := actual_marking_countable h
  let f (b : B₀) := move (P₀) 0 (C₀) b ∘ m
  let Z (u : V → X₀) (y : V) := (T.angular u y,T.horizontalForm u y)
  have hc : ContinuousAt (Z m) x := by
    obtain ⟨l,r⟩ := T.fields_continuous hm hm.continuous ha
    exact l.prodMk_nhds r
  have hc' : ContinuousAt (Z m') x := by
    obtain ⟨l,r⟩ := T.fields_continuous hm' hm'.continuous ha'
    exact l.prodMk_nhds r
  suffices Z m x = Z m' x from ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  by_contra hne
  have hk := (hc.prodMk_nhds hc').eventually
    (isOpen_ne_fun continuous_fst continuous_snd |>.eventually_mem (x := (Z m x,Z m' x)) hne)
  have hl : ∀ᶠ y in 𝓝 x, Z m y ≠ Z m' y ∧ ContinuousAt m' y ∧
      (∀ b, ContinuousAt (f b) y) ∧ ∃ b, f b y = m' y := by
    filter_upwards [hk,ho,same_lift hm,same_lift hm'] with y hy he hr hr'
    exact ⟨hy,hr'.continuous,fun b => (hr.move (C₀) b).continuous,
      ((C₀).orbit_fibres _ _).mp he⟩
  obtain ⟨y,hy,b,hb⟩ := Reflection.overlap_patch hl
  exact hy (Prod.ext (T.marking_forms b hb).1 (T.marking_forms b hb).2)

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseWeak
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseCircle
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutActiveBand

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

variable {s : RealModel (WP.dimension g n) → BorderedWP.Moduli (actualWPPeripheral g n h) 0}

open Boundary Weak

theorem forms_cut (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y))
    {a : ℝ} (ha : a ≤ (turnRadius / 2) ^ 2 / 2)
    {δ : V → ℝ} (hd : ContDiffAt ℝ 1 δ x) (hr : 0 < δ x) :
    Differentials (circle a (pairMoment p q ∘ s) δ (fun y => (T.forms s y).1))
      (turn a (pairMoment p q ∘ s) δ (fun y => (T.forms s y).1) (fun y => (T.forms s y).2)) x := by
  apply circle_weak _ hd hr
  have hh : ∀ᶠ y in 𝓝 x, (pairMoment p q ∘ s) y =
      pairMoment p q (forgetMarking (P₀) 0 (m y)) :=
    he.mono fun _ hy => congrArg (pairMoment p q) hy
  rcases active_band h hs hp ha hm hh (θ := 0) (H := 0)
    (fun _ => ⟨continuousAt_const,continuousAt_const⟩) with hl|⟨hc,_⟩
  · exact Or.inl hl
  by_cases hv : Active h p q (m x)
  · exact Or.inr ⟨hc,T.forms_weak hs hp hm he hv⟩
  have hx : a < (pairMoment p q ∘ s) x := by
    rw [hh.self_of_nhds]
    unfold Active at hv
    nlinarith [turnRadius_pos]
  exact Or.inl ((hc.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => le_of_lt hy)

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

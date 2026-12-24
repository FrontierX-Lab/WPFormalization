import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseDescent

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

theorem forms_turn (hs : 2 < 2 * g + (n - 2)) (hp : p ≠ q) (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, s y = forgetMarking (P₀) 0 (m y))
    (ha : Active h p q (m x)) :
    ContinuousAt (fun y => (T.forms s y).1) x ∧ ContinuousAt (fun y => (T.forms s y).2) x ∧
    ∀ (τ : V) (c : ℝ → V), c 0 = x → HasDerivAt c τ 0 →
      (∀ᶠ t in 𝓝 0, m (c t) = pairTurn h p q t (m x)) →
      (T.forms s x).1 ![τ] = 1 ∧ ∀ v, (T.forms s x).2 ![τ, v] = 0 := by
  have hu := T.forms_near hs hp hm ha he
  obtain ⟨hl,hr⟩ := T.fields_continuous hm hm.continuous ha
  refine ⟨hl.congr_of_eventuallyEq ?_,hr.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hu] with y hy using congrArg Prod.fst hy
  · filter_upwards [hu] with y hy using congrArg Prod.snd hy
  intro τ c h₀ hd ht
  rw [hu.self_of_nhds]
  exact T.lifted_turn h₀ hd ht hm hm.continuous
    (hm.continuous.eventually ((active_open h hs hp).eventually_mem ha))

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

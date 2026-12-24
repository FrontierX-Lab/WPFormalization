import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhasePull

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

variable {r : RealModel (WP.dimension g n) → RealModel (WP.dimension g n)}

variable {s : RealModel (WP.dimension g n) → BorderedWP.Moduli (actualWPPeripheral g n h) 0}

theorem fields_change (hm : Represented m (r x)) (ha : Active h p q (m (r x)))
    (hr : ContDiffAt ℝ 1 r x) :
    T.angular (m ∘ r) x = (T.angular m (r x)).compContinuousLinearMap (fderiv ℝ r x) ∧
    T.horizontalForm (m ∘ r) x =
      (T.horizontalForm m (r x)).compContinuousLinearMap (fderiv ℝ r x) := by
  obtain ⟨S,hS⟩ := T.finite _ ha
  have h₁ : T.inBand S (m (r x)) := hS.self_of_nhds
  have h₂ : T.inBand S ((m ∘ r) x) := h₁
  constructor
  · rw [T.angular_sum h₂,T.angular_sum h₁]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (· v) (T.term_change hm ha hr i).1
  rw [T.horizontal_sum h₂,T.horizontal_sum h₁]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (· v) (T.term_change hm ha hr i).2

theorem forms_change (hm : Represented m (r x)) (ha : Active h p q (m (r x)))
    (hr : ContDiffAt ℝ 1 r x) (he : ∀ᶠ y in 𝓝 (r x), s y = forgetMarking (P₀) 0 (m y))
    {s' : V → U₀} (he' : ∀ᶠ y in 𝓝 x, s' y = s (r y)) :
    (T.forms s' x).1 = (T.forms s (r x)).1.compContinuousLinearMap (fderiv ℝ r x) ∧
    (T.forms s' x).2 = (T.forms s (r x)).2.compContinuousLinearMap (fderiv ℝ r x) := by
  have h₁ : LocalLift (p := p) (q := q) s (r x) m := ⟨hm,ha,he⟩
  have h₂ : LocalLift (p := p) (q := q) s' x (m ∘ r) := by
    refine ⟨represented_change hm hr,ha,?_⟩
    filter_upwards [he',hr.continuousAt.eventually he] with y hy hy' using hy.trans hy'
  rw [T.forms_eq h₁,T.forms_eq h₂]
  exact T.fields_change hm ha hr

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

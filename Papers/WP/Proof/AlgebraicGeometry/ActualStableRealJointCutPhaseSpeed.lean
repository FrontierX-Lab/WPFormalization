import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseCancel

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

variable {c : ℝ → RealModel (WP.dimension g n)}
    {τ : RealModel (WP.dimension g n)}
    (h₀ : c 0 = x) (hd : HasDerivAt c τ 0)
    (he : ∀ᶠ t in 𝓝 (0 : ℝ), m (c t) = pairTurn h p q t (m x))

include h₀ hd he

theorem phase_speed (hm : Represented m x) (ha : Active h p q (m x)) (i : I)
    (hi : T.w i (m x) ≠ 0) : fderiv ℝ (T.f i ∘ m) x τ = 1 := by
  have hf : HasFDerivAt (T.f i ∘ m) (fderiv ℝ (T.f i ∘ m) x) (c 0) := by
    rw [h₀]
    exact ((T.regular i m x hm ha).2.differentiableAt one_ne_zero).hasFDerivAt
  refine (hf.comp_hasDerivAt 0 hd).unique
    (((hasDerivAt_id' (0 : ℝ)).const_add (T.f i (m x))).congr_of_eventuallyEq ?_)
  filter_upwards [he] with t ht
  exact (congrArg (T.f i) ht).trans (T.shift i (m x) hi t)

theorem rho_speed (hm : Represented m x) (ha : Active h p q (m x)) (i : I) :
    fderiv ℝ (T.rho i ∘ m) x τ = T.w i (m x) * deriv turnWindow (T.f i (m x)) := by
  by_cases hi : T.w i (m x) = 0
  · rw [T.rho_critical i (by simp [rho,hi]),hi,zero_mul]
    rfl
  have hf : HasFDerivAt (T.rho i ∘ m) (fderiv ℝ (T.rho i ∘ m) x) (c 0) := by
    rw [h₀]
    exact ((T.rho_regular i hm ha).differentiableAt one_ne_zero).hasFDerivAt
  have hk : HasDerivAt (fun t => turnWindow (T.f i (m x) + t))
      (deriv turnWindow (T.f i (m x))) 0 := by
    simpa only [Function.comp_def,add_zero,mul_one] using
      (((turnWindow_smooth.differentiable (by simp)) (T.f i (m x) + 0)).hasDerivAt.comp 0
        ((hasDerivAt_id' (0 : ℝ)).const_add (T.f i (m x))))
  refine (hf.comp_hasDerivAt 0 hd).unique
    ((hk.const_mul (T.w i (m x))).congr_of_eventuallyEq ?_)
  filter_upwards [he] with t ht
  simp only [Function.comp_apply,rho,ht,T.invariant,T.shift i (m x) hi]

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

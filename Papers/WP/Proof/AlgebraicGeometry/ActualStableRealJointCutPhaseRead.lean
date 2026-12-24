import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPhaseSpeed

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

theorem arm_speed (hm : Represented m x) (ha : Active h p q (m x)) (i : I) :
    T.arm m x i ![τ] = T.rho i (m x) := by
  by_cases hi : T.w i (m x) = 0
  · simp [arm,rho,hi]
  rw [arm,ContinuousAlternatingMap.smul_apply,angle_apply,
    T.phase_speed h₀ hd he hm ha i hi,smul_eq_mul,mul_one]

theorem bend_speed (hm : Represented m x) (ha : Active h p q (m x)) (i : I) (v : V) :
    T.bend m x i ![τ, v] = T.w i (m x) * deriv turnWindow (T.f i (m x)) *
      fderiv ℝ (T.f i ∘ m) x v - fderiv ℝ (T.rho i ∘ m) x v := by
  by_cases hi : T.w i (m x) = 0
  · have hz : T.rho i (m x) = 0 := by simp [rho,hi]
    rw [(T.vanish i hz).2,T.rho_critical i hz,hi]
    simp
  have h₁ : (0 : Fin 2).removeNth ![τ,v] = ![v] := by funext j; fin_cases j; rfl
  have h₂ : (1 : Fin 2).removeNth ![τ,v] = ![τ] := by funext j; fin_cases j; rfl
  rw [bend,realModelOneWedge_apply,Fin.sum_univ_two,h₁,h₂]
  simp [angle_apply,T.rho_speed h₀ hd he hm ha,T.phase_speed h₀ hd he hm ha i hi,
    sub_eq_add_neg]

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

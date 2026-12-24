import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCuffTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLiftTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnSum

/-! A simultaneous lift of any waist rotation in the regular physical chart. -/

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

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
open Boundary
variable {p q : Fin n} {x : RealModel (WP.dimension g n)}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}



open Holonomy
namespace TurnAtlas

variable {h} (T : TurnAtlas h p q)

theorem transverse_zero (ha : Active h p q (m x)) (τ : V)
    (hf : ∀ i, T.rho i (m x) ≠ 0 →
      fderiv ℝ (T.f i ∘ m) x τ = 0 ∧ fderiv ℝ (T.rho i ∘ m) x τ = 0) :
    T.angular m x ![τ] = 0 ∧ ∀ v, T.horizontalForm m x ![τ, v] = 0 := by
  obtain ⟨S,hS⟩ := T.finite (m x) ha
  have hs := hS.self_of_nhds
  constructor
  · rw [T.angular_sum hs,ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : T.rho i (m x) = 0
    · rw [(T.vanish i hi).1]; rfl
    rw [arm,ContinuousAlternatingMap.smul_apply,angle_apply,(hf i hi).1,smul_zero]
  intro v
  rw [T.horizontal_sum hs,ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : T.rho i (m x) = 0
  · rw [(T.vanish i hi).2]; rfl
  have h₁ : (0 : Fin 2).removeNth ![τ, v] = ![v] := by funext j; fin_cases j; rfl
  have h₂ : (1 : Fin 2).removeNth ![τ, v] = ![τ] := by funext j; fin_cases j; rfl
  rw [bend,realModelOneWedge_apply,Fin.sum_univ_two,h₁,h₂]
  simp [angle_apply,(hf i hi).1,(hf i hi).2]

end TurnAtlas

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

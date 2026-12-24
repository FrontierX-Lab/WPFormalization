import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStrip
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



open Weak

theorem vector_unique {d : ℕ} (Ω : Alt d 2) (hn : liouville Ω ≠ 0)
    {u v : RealModel d} (he : ∀ w, Ω ![u, w] = Ω ![v, w]) : u = v := by
  by_contra h
  obtain ⟨f,hf⟩ := shear_zero (u - v) (sub_ne_zero.mpr h)
  have hz (w) : Ω ![u - v, w] = 0 := by
    rw [show ![u - v, w] = Function.update ![u, w] 0 (u - v) by
      funext i; fin_cases i <;> rfl,ContinuousAlternatingMap.map_update_sub]
    rw [show Function.update ![u, w] 0 u = ![u, w] by funext i; fin_cases i <;> rfl,
      show Function.update ![u, w] 0 v = ![v, w] by funext i; fin_cases i <;> rfl,he,sub_self]
  have he' : Ω.compContinuousLinearMap (shift f (u - v)) = Ω :=
    shift_two f 0 (u - v) Ω rfl (fun w _ => hz w) (ContinuousLinearMap.id ℝ _) (fun _ => rfl)
  have h' := liouville_pullback Ω (shift f (u - v))
  rw [hf,he',zero_mul] at h'
  exact hn h'

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

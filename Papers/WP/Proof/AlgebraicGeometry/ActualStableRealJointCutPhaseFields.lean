import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnCuff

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

def rho (i : I) (z : X₀) := T.w i z * turnWindow (T.f i z)

def arm (m : V → X₀) (x : V) (i : I) :=
  T.rho i (m x) • angleForm (T.f i ∘ m) x

def bend (m : V → X₀) (x : V) (i : I) :=
  realModelOneWedge (fderiv ℝ (T.rho i ∘ m) x) (angleForm (T.f i ∘ m) x)

def angular (m : V → X₀) (x : V) : Alt d 1 := ∑' i, T.arm m x i
def horizontalForm (m : V → X₀) (x : V) : Alt d 2 := ∑' i, T.bend m x i

theorem rho_nonneg (i : I) (z : X₀) : 0 ≤ T.rho i z :=
  mul_nonneg (T.nonneg _ _) (turnWindow_nonneg _)

theorem rho_critical (i : I) (hz : T.rho i (m x) = 0) :
    fderiv ℝ (T.rho i ∘ m) x = 0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Eventually.of_forall fun y => hz.le.trans (T.rho_nonneg i (m y))

theorem rho_regular (i : I) (hm : Represented m x) (ha : Active h p q (m x)) :
    ContDiffAt ℝ 1 (T.rho i ∘ m) x := by
  obtain ⟨hw,hf⟩ := T.regular i m x hm ha
  exact hw.mul ((turnWindow_smooth.of_le (show 1 ≤ ∞ by simp)).contDiffAt.comp x hf)

theorem vanish (i : I) (hz : T.rho i (m x) = 0) :
    T.arm m x i = 0 ∧ T.bend m x i = 0 := by
  rw [arm,hz,zero_smul,bend,T.rho_critical i hz]
  refine ⟨rfl, ContinuousAlternatingMap.ext fun v => ?_⟩
  simp [realModelOneWedge_apply]

end TurnAtlas
end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

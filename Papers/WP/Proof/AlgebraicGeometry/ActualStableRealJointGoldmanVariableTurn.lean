import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTurnVelocity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPairingIncrement
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPath

/-! The cross term of a variable physical twist is the cuff derivative wedged with its time. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


theorem turn_length (i : Fin d₀) (t : V → ℝ) (q : V → Raw) :
    cuff D i ∘ toMarkedClass ∘ (fun y => Holonomy.turn F (q y) i (t y)) =
      cuff D i ∘ toMarkedClass ∘ q :=
  funext fun y => (Origin.moved F (turn_moves F (q y) i (t y))).2.1 i

theorem variable_turn {t : V → ℝ} (hu : Regular u x) (ht : ContDiffAt ℝ 1 t x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (v w : V) :
    surfaceFunctional (hu.turns F j ht) R hp w v =
      surfaceFunctional (hu.turns F j (t := fun _ => t x) contDiffAt_const) R hp w v +
        (fderiv ℝ (cuff D j ∘ (Z₀)) x v * fderiv ℝ t x w -
          fderiv ℝ (cuff D j ∘ (Z₀)) x w * fderiv ℝ t x v) := by
  have h := hu.turns F j ht
  have h₀ := hu.turns F j (t := fun _ => t x) contDiffAt_const
  have ha := pairing_turn_left F h₀ R hp v
  have hb := pairing_turn_left F h R hp w
  rw [turn_length] at ha hb
  exact pairing_increment R (velocity_cocycle h₀ v) (velocity_cocycle h w)
    (velocity_cocycle h₀ w) (peripheral_ends h₀ v R hp).choose_spec
    (peripheral_ends h₀ w R hp).choose_spec (peripheral_ends h w R hp).choose_spec
    (turn_velocity F hu ht j v) (turn_velocity F hu ht j w) ha hb

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

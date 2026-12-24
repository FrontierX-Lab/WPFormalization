import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedTotal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedPrimitive

/-! The ordinary cup is independent of the chosen waist on a closed surface. -/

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

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem closed_surface (hu : Regular u x) (R : Cut D j)
    (hp : ∀ b ∈ ends R, Peripheral P b) (he : ends R = []) (v w : V) :
    surfaceFunctional hu R hp w v = total (cup (u x) (velocity hu v) (velocity hu w)) R := by
  change pairing R (u x) (velocity hu v) (velocity hu w) (peripheral_ends hu w R hp).choose = _
  generalize (peripheral_ends hu w R hp).choose = Y
  rw [pairing_total,penalty,he,List.map_nil,List.sum_nil,sub_zero]

theorem closed_recut (hn : n = 0) (hu : Regular u x) (R : Cut D j)
    (hp : ∀ b ∈ ends R, ForwardEnd P b) (he : (ends R).length = n)
    {k : Fin d₀} (S : Cut D k)
    (hq : ∀ b ∈ ends S, ForwardEnd P b) (hf : (ends S).length = n) (v w : V) :
    surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v =
      surfaceFunctional hu S (fun a ha => (hq a ha).peripheral) w v := by
  subst n
  have hR := List.length_eq_zero_iff.mp he
  have hS := List.length_eq_zero_iff.mp hf
  rw [closed_surface hu R _ hR,closed_surface hu S _ hS]
  exact Shore.closed_total _ (cup_closed (velocity_cocycle hu v) (velocity_cocycle hu w)) R hR S hS

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

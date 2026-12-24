import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedReversal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSurfaceLines
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedRecut

/-! Reflection reverses the cup pairing on closed surfaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.ScreenedFiniteCap WPSource

namespace Physical.Holonomy.Goldman.Periods.Reflection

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
local notation "SL₂" => SL(2, ℝ)
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'
local notation "J₀" => UpperHalfPlane.J

section

variable (e : MulAut (Deck G.val))
  (h : ∀ z a, (u' z).val.hom a = reflectingPSL ((u z).val.hom (e a)))

include h

theorem closed_mirror (hc : CuffReversal D e) (hu : Regular u x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (he : ends R = []) (v w : V) :
    surfaceFunctional (mirror_regular e h hu) R hp w v = -surfaceFunctional hu R hp w v := by
  rw [closed_surface _ R hp he,closed_surface hu R hp he]
  have heq : cup (u' x) (velocity (mirror_regular e h hu) v)
      (velocity (mirror_regular e h hu) w) =
      fun a b => cup (u x) (velocity hu v) (velocity hu w) (e a) (e b) := by
    funext a b
    rw [cup, mirror_velocity e h hu, mirror_velocity e h hu, h,mirror_act,mirror_trace]
    rfl
  rw [heq]
  exact Shore.mirror_total _ (cup_closed (velocity_cocycle hu v) (velocity_cocycle hu w)) e hc R he

end

theorem closed_fixed_lines (F₀ : ClassicalFNCoordinates D L)
    (e : MulAut (Deck G.val))
    (hc : CuffReversal D e)
    (h : ∀ z a, (u' z).val.hom a = reflectingPSL ((u z).val.hom (e a)))
    (hu : Regular u x) (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b)
    (he : ends R = []) (v w : V)
    (hv : ∀ᶠ t : ℝ in 𝓝 0, toMarkedClass (u (x + t • v)) =
      toMarkedClass (u' (x + t • v)))
    (hw : ∀ᶠ t : ℝ in 𝓝 0, toMarkedClass (u (x + t • w)) =
      toMarkedClass (u' (x + t • w))) :
    surfaceFunctional hu R hp w v = 0 := by
  have hs := surface_lines F₀ hu (mirror_regular e h hu) R hp v w hv hw
  rw [closed_mirror e h hc hu R hp he v w] at hs
  exact eq_zero_of_neg_eq hs

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTurnFrame

/-! Peripheral corrections do not depend on the shore frame. -/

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

variable {u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'

theorem shore_penalty (hu : Regular u x) (hu' : Regular u' x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b)
    (h : ∀ b ∈ ends R, ∃ k, OnShore u u' x k b) (v w : V) :
    penalty (u' x) (ends R) (velocity hu' v) (peripheral_ends hu' w R hp).choose =
      penalty (u x) (ends R) (velocity hu v) (peripheral_ends hu w R hp).choose := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  obtain ⟨k,hk⟩ := h b hb
  let Y := (peripheral_ends hu w R hp).choose
  have hz : velocity hu' w b = cob (u' x) (act k (Y b)) b := by
    rw [frame_velocity hu hu' hk, (peripheral_ends hu w R hp).choose_spec b hb]
    simp only [cob, map_sub, shore_action hk, Y]
  refine (primitive_independent _ _ _ b _ _ _
    ((peripheral_ends hu' v R hp).choose_spec b hb)
    ((peripheral_ends hu' w R hp).choose_spec b hb) hz).trans ?_
  simp only [primitive,frame_velocity hu hu' hk, shore_action hk, trace_act, Y]

theorem shore_strip (hu : Regular u x) (hu' : Regular u' x)
    {a b : Word} {k : PSL2}
    (hr : OnShore u u' x k a)
    (hb : OnShore u u' x 1 (returnEdge a b))
    (hs : ∀ᶠ z in 𝓝 x, (u' z).val.hom b = k * (u z).val.hom b * 1) (v w : V) :
    strip (cup (u' x) (velocity hu' v) (velocity hu' w)) a b =
      strip (cup (u x) (velocity hu v) (velocity hu w)) a b := by
  have hb' := hs.self_of_nhds
  rw [mul_one] at hb'
  apply congrArg₂ (· - ·)
  · unfold cup
    rw [frame_velocity hu hu' hr, frame_velocity hu hu' hs, shore_action hr, trace_act]
  · unfold cup
    rw [frame_velocity hu hu' hs, frame_velocity hu hu' hb, act_one, hb', act_mul, trace_act]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

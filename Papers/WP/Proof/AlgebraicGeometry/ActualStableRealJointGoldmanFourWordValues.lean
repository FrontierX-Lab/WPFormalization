import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanWordArea

/-! The actual four-ended relative pairing from the original squared traces. -/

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

open FreeGroup (of)
open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Leading.Fixed Leading.Fixed.Full

local notation "W₄" => Deck fourSurface.Source.val
local notation "P₄" => fourSurface.P
local notation "D₄" => actualWPPants 0 4 (by decide)
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)

variable (B : ClassicalFNCoordinates (D₄) 0)
  {f : RealModel 1 → BorderedWP.MarkedRepresentation (P₄) 0} {y : RealModel 1}

local notation "m₄" => BorderedWP.toMarkedClass ∘ f


theorem four_word_values (h : SmoothTraces f y) :
    let ρ := (leftProbe B (0 : Fin 1)).normalizedRep ((m₄) y)
    let U := velocity (regular_four_traces B h) e₄
    let W := velocity (regular_four_traces B h) r₄
    let J := wordJacobian B f y (0 : Fin 1)
    let s := wordScale B (f y) (0 : Fin 1)
    0 < s ∧ J = s * fnJacobian (intrinsicFN B) (m₄) y ∧
    ∃ (a b c d : W₄) (Y : W₄ → Mat),
      a * b = ((D₄).axis (0 : Fin 1)).deck ∧ c * d = ((D₄).axis (0 : Fin 1)).deck⁻¹ ∧
      (∀ u ∈ [a, b, c, d], ForwardEnd (P₄) u ∧ PositiveParabolicPSL (ρ.val.hom u)) ∧
      EndCondition ρ [a, b, c, d] W Y ∧
      J = s * (cup ρ U W a b + cup ρ U W c d + cup ρ U W (a * b) (c * d) -
          penalty ρ [a, b, c, d] U Y) := by
  obtain ⟨a, b, c, d, Y, ha, hb, hp, hY, hc⟩ := four_positive_jacobian B h
  have he := word_jacobian B h (0 : Fin 1) rfl
  exact ⟨word_scale_pos B _ _, he, a, b, c, d, Y, ha, hb, hp, hY,
    he.trans (congrArg (_ * ·) hc)⟩

theorem four_trace_sign (h : SmoothTraces f y) :
    0 < fnJacobian (intrinsicFN B) (m₄) y ↔ 0 < wordJacobian B f y (0 : Fin 1) := by
  rw [word_jacobian B h _ rfl, mul_pos_iff_of_pos_left (word_scale_pos B _ _)]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

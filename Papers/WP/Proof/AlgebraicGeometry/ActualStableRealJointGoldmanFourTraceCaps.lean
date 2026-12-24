import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShiftedEnds
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTraceFN

/-! The real trace chart computes the oriented relative integral for all four ends. -/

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

variable {L₄ : Fin 4 → ℝ} (B : ClassicalFNCoordinates (D₄) L₄)
  {f : RealModel 1 → BorderedWP.MarkedRepresentation (P₄) L₄} {y : RealModel 1}

local notation "m₄" => BorderedWP.toMarkedClass ∘ f

theorem regular_four_traces (h : SmoothTraces f y) :
    Regular ((leftProbe B (0 : Fin 1)).normalizedRep ∘ (m₄)) y := by
  obtain ⟨hc, he⟩ := smooth_parameters (intrinsicFN B) (coordinates_smooth_traces B h)
  obtain ⟨hl, ht⟩ := he (0 : Fin 1)
  exact four_regular B hc hl ht

theorem four_trace_surface (h : SmoothTraces f y)
    (R : Cut (D₄) (0 : Fin 1)) (hp : ∀ b ∈ ends R, Peripheral (P₄) b) :
    fnJacobian (intrinsicFN B) (m₄) y =
      surfaceFunctional (regular_four_traces B h) R hp r₄ e₄ := by
  have he : BorderedWP.toMarkedClass ∘ ((leftProbe B (0 : Fin 1)).normalizedRep ∘ (m₄)) = (m₄) :=
    funext fun z => ((leftProbe B (0 : Fin 1)).normalized ((m₄) z)).choose_spec.1
  have hu := jacobian_surface B rfl (regular_four_traces B h) R hp
  rw [he] at hu
  exact hu

theorem four_trace_caps (h : SmoothTraces f y) :
    let ρ := ((leftProbe B (0 : Fin 1)).normalizedRep ∘ (m₄)) y
    let U := velocity (regular_four_traces B h) e₄
    let W := velocity (regular_four_traces B h) r₄
    ∃ (R : Cut (D₄) (0 : Fin 1)), (ends R).length = 4 ∧
      (∀ b ∈ ends R, Peripheral (P₄) b) ∧
      ∀ (X Z : Mat), ∃ I K,
        Caps ρ (shifted ρ U X) R (segment (shifted ρ U X)) I ∧
        Caps ρ (shifted ρ W Z) R (segment (shifted ρ W Z)) K ∧
        fnJacobian (intrinsicFN B) (m₄) y =
          capped R (simplex ρ (shifted ρ U X)) (simplex ρ (shifted ρ W Z)) I K := by
  obtain ⟨a, b, c, d, R, he, _, _, hp⟩ := four_end_words
  refine ⟨R, by simp [he], hp, ?_⟩
  intro X Z
  have hu := regular_four_traces B h
  have ha := straight (shifted_cocycle (velocity_cocycle hu e₄) X)
  have hb := straight (shifted_cocycle (velocity_cocycle hu r₄) Z)
  obtain ⟨⟨I, hi⟩, ⟨K, hk⟩, hh⟩ :=
    shifted_caps (g := 0) (n := 4) hu R hp e₄ r₄ X Z ha hb
  exact ⟨I, K, hi, hk, (four_trace_surface B h R hp).trans (hh I K hi hk).symm⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

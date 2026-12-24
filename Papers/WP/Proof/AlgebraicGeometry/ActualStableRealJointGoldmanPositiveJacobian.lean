import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPositivePolygon

/-! The four positive cusp corrections on the same real chart as the trace derivatives. -/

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

theorem four_positive_jacobian (h : SmoothTraces f y) :
    let ρ := (leftProbe B (0 : Fin 1)).normalizedRep ((m₄) y)
    let U := velocity (regular_four_traces B h) e₄
    let W := velocity (regular_four_traces B h) r₄
    ∃ (a b c d : W₄) (Y : W₄ → Mat),
      a * b = ((D₄).axis (0 : Fin 1)).deck ∧ c * d = ((D₄).axis (0 : Fin 1)).deck⁻¹ ∧
      (∀ u ∈ [a, b, c, d], ForwardEnd (P₄) u ∧ PositiveParabolicPSL (ρ.val.hom u)) ∧
      EndCondition ρ [a, b, c, d] W Y ∧
      fnJacobian (intrinsicFN B) (m₄) y =
        cup ρ U W a b + cup ρ U W c d + cup ρ U W (a * b) (c * d) -
          penalty ρ [a, b, c, d] U Y := by
  obtain ⟨a, b, c, d, R, he, hab, hcd, hp⟩ := four_positive_ends
  obtain ⟨⟨T⟩, _⟩ := four_deck ⟨D₄⟩
  have hu := regular_four_traces B h
  have hU := velocity_cocycle hu e₄
  have hW := velocity_cocycle hu r₄
  obtain ⟨z, hz⟩ := free_primitive T _ (cup_closed hU hW)
  have hw : a * b * (c * d) = 1 := by rw [hab, hcd, mul_inv_cancel]
  have ht : ∀ u ∈ ends R, Peripheral (P₄) u := fun u h' => (hp u h').peripheral
  have hY := peripheral_ends (g := 0) (n := 4) hu r₄ R ht
  refine ⟨a, b, c, d, hY.choose, hab, hcd, ?_, he ▸ hY.choose_spec, ?_⟩
  · intro u hm
    have hu' := hp u (he.symm ▸ hm)
    exact ⟨hu', hu'.positive B _ (actualWPPeripheral_positive _ _ _)⟩
  exact (four_trace_surface B h R ht).trans (four_cup R he hw hU hz hY.choose)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

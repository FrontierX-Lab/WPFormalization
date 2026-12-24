import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFourCorrected
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShift

/-! Changing frames in the relative cup product keeps every peripheral term. -/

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

open SmoothCurves
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr
local notation "D₀" => actualWPPants g n hr

variable (F₀ : ClassicalFNCoordinates (actualWPPants g n hr) L)
  {r : RealModel (WP.dimension g n) → MarkedRepresentation (actualWPPeripheral g n hr) L}

local notation "Z₁" => BorderedWP.toMarkedClass ∘ r
local notation "A₀" => intrinsicFN F₀

variable {ρ : BorderedWP.MarkedRepresentation P L} {U W Y : Deck G.val → Mat}

theorem shift_ends {l : List Word} (h : EndCondition ρ l W Y) (Z : Mat) :
    EndCondition ρ l (shifted ρ W Z) (fun a => Y a + Z) := by
  intro a ha
  rw [shifted, Pi.add_apply, h a ha, cob_add, Pi.add_apply]

theorem shifted_relative (R : Cut D j) (h : Cocycle ρ U) (k : Cocycle ρ W)
    (hy : EndCondition ρ (ends R) W Y) (X Z : Mat) :
    pairing R ρ (shifted ρ U X) (shifted ρ W Z) (fun a => Y a + Z) =
      pairing R ρ U W Y := by
  rw [show shifted ρ W Z = W + cob ρ Z from rfl, relative_gauge R (shifted_cocycle h X)]
  let B := pairingLeft R ρ W Y
  have hb : B (cob ρ X) = 0 := pairing_left R k hy X
  change B (U + cob ρ X) = B U
  rw [map_add, hb, add_zero]

theorem shifted_caps (hu : Regular u x) (R : Cut D j)
    (hp : ∀ b ∈ ends R, Peripheral P b) (v w : V) (X Z : Mat)
    {a b : Word → ℝ → Mat} {B H : Word → Word → Square → Mat}
    (ha : pathData (u x) (shifted (u x) (velocity hu v) X) a B)
    (hb : pathData (u x) (shifted (u x) (velocity hu w) Z) b H) :
    (∃ I, Caps (u x) (shifted (u x) (velocity hu v) X) R a I) ∧
    (∃ K, Caps (u x) (shifted (u x) (velocity hu w) Z) R b K) ∧
    ∀ I K, Caps (u x) (shifted (u x) (velocity hu v) X) R a I →
      Caps (u x) (shifted (u x) (velocity hu w) Z) R b K →
      capped R B H I K = surfaceFunctional hu R hp w v := by
  have he := (peripheral_ends hu v R hp).choose_spec
  have hf := (peripheral_ends hu w R hp).choose_spec
  refine ⟨⟨_, fill_caps ha (shift_ends he X)⟩, ⟨_, fill_caps hb (shift_ends hf Z)⟩, ?_⟩
  intro I K hi hk
  exact (capped_independent ha hb hi hk (shift_ends hf Z)).trans
    (shifted_relative R (velocity_cocycle hu v) (velocity_cocycle hu w) hf X Z)

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

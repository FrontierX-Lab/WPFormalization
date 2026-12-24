import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedPrimitive

/-! The relative cup is independent of positive cuts and actual marking lifts. -/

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

theorem pointed_surface (hn : 0 < n) (hu : Regular u x) (R : Cut D j)
    (hp : ∀ b ∈ ends R, ForwardEnd P b) (he : (ends R).length = n) (v w : V) :
    ∃ z : Word → ℝ, cup (u x) (velocity hu v) (velocity hu w) = diff z ∧
      surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v =
        ∑ t, residue (u x) (velocity hu v) (velocity hu w) z (ConjClasses.mk (P.generator t)) := by
  obtain ⟨z,hz⟩ := pointed_cup hn (velocity_cocycle hu v) (velocity_cocycle hu w)
  exact ⟨z,hz,surface_all_ends hu R hp he v w hz⟩

theorem pointed_recut (hn : 0 < n) (hu : Regular u x) (R : Cut D j)
    (hp : ∀ b ∈ ends R, ForwardEnd P b) (he : (ends R).length = n)
    {D' : ReferencePants G P g} {k : Fin d₀} (S : Cut D' k)
    (hq : ∀ b ∈ ends S, ForwardEnd P b) (hf : (ends S).length = n) (v w : V) :
    surfaceFunctional hu R (fun a ha => (hp a ha).peripheral) w v =
      surfaceFunctional hu S (fun a ha => (hq a ha).peripheral) w v := by
  obtain ⟨z,hz⟩ := pointed_cup hn (velocity_cocycle hu v) (velocity_cocycle hu w)
  rw [surface_all_ends hu R hp he v w hz, surface_all_ends hu S hq hf v w hz]

theorem pointed_twist (hn : 0 < n) (hu : Regular u x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, ForwardEnd P b) (he : (ends R).length = n) (w : V) :
    let W := Goldman.tangent F (u x) j
    ∃ z : Word → ℝ, cup (u x) (velocity hu w) W = diff z ∧
      (∑ t, residue (u x) (velocity hu w) W z (ConjClasses.mk (P.generator t))) =
        fderiv ℝ (cuff D j ∘ (Z₀)) x w := by
  obtain ⟨z,hz⟩ := pointed_cup hn (velocity_cocycle hu w) (tangent_cocycle F _ j)
  exact ⟨z,hz,contract_all_ends F hu R hp he w hz⟩

theorem pointed_moved (hn : 0 < n) (a : M.geometricAut) (hu : Regular u x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (v w : V) :
    surfaceFunctional (regular_moved C a hu) R hp w v = surfaceFunctional hu R hp w v := by
  obtain ⟨z,hz⟩ := pointed_cup hn (velocity_cocycle hu v) (velocity_cocycle hu w)
  exact primitive_surface_moved C a hu R hp hz

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

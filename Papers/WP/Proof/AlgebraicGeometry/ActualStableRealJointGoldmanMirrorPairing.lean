import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorGenerators

/-! Orientation reversal of the actual four-ended cuff pairing, including critical charts. -/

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

theorem mirror_surface {α : Type*} (B : FreeGroup α ≃* Word)
    (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i))) (hu : Regular u x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (v w : V) :
    surfaceFunctional (mirror_regular e h hu) R hp w v = -surfaceFunctional hu R hp w v := by
  obtain ⟨z, hz⟩ := free_primitive B _ (cup_closed (velocity_cocycle hu v) (velocity_cocycle hu w))
  rw [surface_residues _ R hp v w (mirror_cup e h hu hz), surface_residues hu R hp v w hz,
    List.sum_neg, endClasses, List.map_map, List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  exact mirror_residue e h hu hz (hp b hb) (mirror_peripheral e he (hp b hb))
end

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Leading.Fixed Leading.Fixed.Full

local notation "W₄" => Deck fourSurface.Source.val
local notation "P₄" => fourSurface.P
local notation "D₄" => actualWPPants 0 4 (by decide)
local notation "F₄" => actualWPStableFN 0 4 (by decide) 0 (fun _ => le_rfl)
local notation "Raw₄" => BorderedWP.MarkedRepresentation (P₄) 0

theorem four_mirror (e : MulAut (W₄))
    (he : ∀ i, IsConj ((P₄).generator i) (e ((P₄).generator i)) ∨
      IsConj ((P₄).generator i)⁻¹ (e ((P₄).generator i)))
    (f f' : RealModel 1 → Raw₄)
    (h : ∀ z a, (f' z).val.hom a = reflectingPSL ((f z).val.hom (e a)))
    {y : RealModel 1} (hu : Regular f y) (v w : RealModel 1) :
    cuffPairing (intrinsicFN (F₄)) (toMarkedClass ∘ f') y v w =
      -cuffPairing (intrinsicFN (F₄)) (toMarkedClass ∘ f) y v w := by
  obtain ⟨⟨T⟩, R, hp⟩ := four_deck ⟨D₄⟩
  have ha := mirror_generators (F₄) (actualWPPeripheral_positive _ _ _) e (f y) (f' y) (h y) he
  have hb := mirror_regular (g := 0) (n := 4) (u := f) (u' := f') e h hu
  rw [single_surface (F₄) rfl hb R hp, single_surface (F₄) rfl hu R hp]
  exact mirror_surface (g := 0) (n := 4) (u := f) (u' := f') e h T ha hu R hp v w

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

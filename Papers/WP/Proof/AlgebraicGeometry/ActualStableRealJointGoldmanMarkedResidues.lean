import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFreeSurface
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAtlas

/-! Oriented peripheral residues are unchanged by genuine re-marking. -/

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

theorem peripheral_class (a : M.geometricAut) {b : Word} (hb : Peripheral P b) :
    IsConj b (a.val.symm b) := by
  obtain ⟨i, d, rfl | rfl⟩ := hb
  · obtain ⟨t, ht⟩ := ((M.geometric_mem _).mp (a⁻¹).property).1 i
    change a.val.symm (P.generator i) = _ at ht
    refine isConj_iff.mpr ⟨a.val.symm d * t * d⁻¹, ?_⟩
    rw [map_mul, map_mul, map_inv, ht]
    group
  obtain ⟨t, ht⟩ := ((M.geometric_mem _).mp (a⁻¹).property).1 i
  change a.val.symm (P.generator i) = _ at ht
  refine isConj_iff.mpr ⟨a.val.symm d * t * d⁻¹, ?_⟩
  rw [map_mul, map_mul, map_inv, map_inv, ht]
  group

theorem moved_cup (a : M.geometricAut) (hu : Regular u x) {v w : V} {z : Word → ℝ}
    (hz : cup (u x) (velocity hu v) (velocity hu w) = diff z) :
    cup (moved C a u x) (velocity (regular_moved C a hu) v)
      (velocity (regular_moved C a hu) w) = diff (z ∘ a.val.symm) := by
  funext b c
  change cup (u x) (velocity hu v) (velocity hu w) (a.val.symm b) (a.val.symm c) = _
  rw [hz, diff, diff, Function.comp_apply, Function.comp_apply, Function.comp_apply, map_mul]

theorem primitive_surface_moved (a : M.geometricAut) (hu : Regular u x)
    (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) {v w : V} {z : Word → ℝ}
    (hz : cup (u x) (velocity hu v) (velocity hu w) = diff z) :
    surfaceFunctional (regular_moved C a hu) R hp w v = surfaceFunctional hu R hp w v := by
  let ha := regular_moved C a hu
  have hz' := moved_cup C a hu hz
  rw [surface_residues ha R hp v w hz', surface_residues hu R hp v w hz]
  apply congrArg List.sum
  rw [endClasses, List.map_map, List.map_map]
  apply List.map_congr_left
  intro b hb
  obtain ⟨X, hX⟩ := peripheral_velocity ha v (hp b hb)
  obtain ⟨Y, hY⟩ := peripheral_velocity ha w (hp b hb)
  have hx : velocity hu v (a.val.symm b) = cob (u x) X (a.val.symm b) := hX
  have hy : velocity hu w (a.val.symm b) = cob (u x) Y (a.val.symm b) := hY
  rw [Function.comp_apply, Function.comp_apply,
    residue_value (velocity_cocycle ha v) (velocity_cocycle ha w) hz' hX hY,
    ConjClasses.mk_eq_mk_iff_isConj.mpr (peripheral_class a (hp b hb)),
    residue_value (velocity_cocycle hu v) (velocity_cocycle hu w) hz hx hy]
  rfl

theorem free_surface_moved {α : Type*} (B : FreeGroup α ≃* Word) (a : M.geometricAut)
    (hu : Regular u x) (R : Cut D j) (hp : ∀ b ∈ ends R, Peripheral P b) (v w : V) :
    surfaceFunctional (regular_moved C a hu) R hp w v = surfaceFunctional hu R hp w v := by
  obtain ⟨z, hz⟩ := free_primitive B _ (cup_closed (velocity_cocycle hu v) (velocity_cocycle hu w))
  exact primitive_surface_moved C a hu R hp hz

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorVelocity

/-! Reversing a peripheral word reverses its corrected residue. -/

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

variable {ρ : BorderedWP.MarkedRepresentation P L} {U W : Deck G.val → Mat}
    {a : Deck G.val} {X Y : Mat} {z : Deck G.val → ℝ}

theorem cap_inverse (hu : Cocycle ρ U) (hx : U a = cob ρ X a) :
    U a⁻¹ = cob ρ X a⁻¹ := by
  have h := hu 1 1
  rw [one_mul, map_one, act_one] at h
  have h₀ : U 1 = 0 := (left_eq_add.mp h)
  have he := hu a⁻¹ a
  rw [inv_mul_cancel, h₀, hx, cob, map_sub, ← act_mul, ← map_mul, inv_mul_cancel,
    map_one, act_one] at he
  rw [eq_neg_of_add_eq_zero_left he.symm, neg_sub, cob]

theorem residue_inverse (hu : Cocycle ρ U) (hw : Cocycle ρ W) (hz : cup ρ U W = diff z)
    (hx : U a = cob ρ X a) (hy : W a = cob ρ Y a) :
    residue ρ U W z (ConjClasses.mk a⁻¹) = -residue ρ U W z (ConjClasses.mk a) := by
  rw [residue_value hu hw hz (cap_inverse hu hx) (cap_inverse hw hy),
    residue_value hu hw hz hx hy]
  have hc (t : Word) : diff z t a = diff (primitive ρ U Y) t a := by
    rw [← hz, ← cup_cob hu, cup, cup, hy]
  have h₁ := hc 1
  have h₂ := hc a⁻¹
  rw [diff, diff, one_mul] at h₁
  rw [diff, diff, inv_mul_cancel] at h₂
  linarith only [h₁, h₂]

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

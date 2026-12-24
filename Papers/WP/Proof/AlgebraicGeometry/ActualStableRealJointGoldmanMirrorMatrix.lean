import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPositiveJacobian
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.ReflectFrickeGroup

/-! Reflection in the imaginary axis on the relative trace pairing. -/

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

def mirror : Mat →ₗ[ℝ] Mat where
  toFun X := (J₀).val * X * J₀⁻¹.val
  map_add' X Y := by simp only [mul_add, add_mul]
  map_smul' t X := by rw [mul_smul_comm, smul_mul_assoc]; rfl

theorem mirror_entries (X : Mat) :
    mirror X = !![X 0 0, -X 0 1; -X 1 0, X 1 1] := by
  change (J₀).val * X * J₀⁻¹.val = _
  have hi : J₀⁻¹ = J₀ := inv_eq_of_mul_eq_one_right (by rw [← sq, UpperHalfPlane.J_sq])
  rw [hi]
  change !![(-1 : ℝ), 0; 0, 1] * X * !![(-1 : ℝ), 0; 0, 1] = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem mirror_mul (X Y : Mat) : mirror (X * Y) = mirror X * mirror Y := by
  change (J₀).val * (X * Y) * J₀⁻¹.val = (J₀).val * X * J₀⁻¹.val * ((J₀).val * Y * J₀⁻¹.val)
  simp only [mul_assoc, ← mul_assoc J₀⁻¹.val (J₀).val, Units.inv_mul, one_mul]

theorem mirror_trace (X Y : Mat) : trace (mirror X) (mirror Y) = trace X Y := by
  rw [trace, trace, ← mirror_mul, mirror_entries]
  simp [Matrix.trace, Fin.sum_univ_two]

def mirrorSL (A : SL₂) : SL₂ :=
  ⟨mirror A.val, by
    rw [mirror_entries]
    simp [Matrix.det_fin_two]
    simpa only [Matrix.det_fin_two] using A.property⟩

theorem mirror_proj (A : SL₂) : proj (mirrorSL A) = reflectingPSL (proj A) := rfl

theorem mirror_inv (A : SL₂) : (mirrorSL A)⁻¹ = mirrorSL (A⁻¹) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change mirror A.val * mirror (A⁻¹).val = 1
  rw [← mirror_mul, mul_inv]
  change (J₀).val * (1 : Mat) * J₀⁻¹.val = 1
  rw [mul_one, Units.mul_inv]

theorem mirror_act (a : PSL2) (X : Mat) :
    act (reflectingPSL a) (mirror X) = mirror (act a X) := by
  obtain ⟨A, ha⟩ := QuotientGroup.mk_surjective a
  rw [← show proj A = a from ha, ← mirror_proj, act_proj, act_proj, mirror_inv,
    mirror_mul, mirror_mul]
  rfl

end Physical.Holonomy.Goldman.Periods.Reflection

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

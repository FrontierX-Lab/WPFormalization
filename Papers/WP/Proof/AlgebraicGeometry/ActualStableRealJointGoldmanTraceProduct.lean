import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTraceFilter

/-! The dominant coefficient of an axial trace sequence reads a product of opposite entries. -/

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

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

local notation "SL₂" => SL(2, ℝ)
local notation "mD" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "tr" A:max => Matrix.trace (Subtype.val (A : SL(2, ℝ)))
local notation "up" => ((0, 1, 0, 1) : Slot)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
  {l t : E → ℝ} {B : E → SL(2, ℝ)}

open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.Classification

theorem diagonal_power (l : ℝ) (j : ℕ) : mD l ^ j = mD (j * l) := by
  induction j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    apply Subtype.ext
    ext i k
    fin_cases i <;> fin_cases k <;> simp [diagonal_val]
  | succ j ih => rw [pow_succ, ih, ← diagonal_add, Nat.cast_succ, add_mul, one_mul]

theorem axial_trace (B C : SL₂) (s : ℝ) :
    Real.exp s * tr(B * (mD s * C * (mD s)⁻¹)) =
      B 0 1 * C 1 0 + (B 0 0 * C 0 0 + B 1 1 * C 1 1) * Real.exp s +
      B 1 0 * C 0 1 * (Real.exp s) ^ 2 := by
  have he : Real.exp s = Real.exp (s / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [he, diagonal_inv]
  simp [Matrix.trace_fin_two, WP.Geometry.HyperbolicModel.Axial.diagonal,
    Matrix.SpecialLinearGroup.diag2, Matrix.SpecialLinearGroup.diag2n, Matrix.diagonal_apply,
    Matrix.mul_apply, Fin.sum_univ_two, neg_div, Real.exp_neg]
  field_simp
  ring

def traceSquare (g : PSL2) : ℝ := originalAbsoluteTrace g ^ 2

theorem trace_project (A : SL₂) : traceSquare (proj A) = tr A ^ 2 := by
  rw [traceSquare, show originalAbsoluteTrace (proj A) = |tr A| from
    originalAbsoluteTrace_project A, sq_abs]

def probeSequence (q : ℝ) (a b c : PSL2) (j : ℕ) : ℝ :=
  (q ^ j) ^ 2 * traceSquare (b * (a ^ j * c * (a ^ j)⁻¹))

theorem trace_product (B C : SL₂) (l : ℝ) :
    traceFilter (Real.exp l)
      (probeSequence (Real.exp l) (proj (mD l)) (proj B) (proj C)) =
        traceFactor (Real.exp l) * (B 1 0 * C 0 1) ^ 2 := by
  apply trace_filter_value _ (B 0 1 * C 1 0) (B 0 0 * C 0 0 + B 1 1 * C 1 1)
  intro j
  rw [probeSequence, ← map_pow, ← map_inv, ← map_mul, ← map_mul, ← map_mul,
    trace_project, diagonal_power, ← mul_pow, ← Real.exp_nat_mul, axial_trace]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

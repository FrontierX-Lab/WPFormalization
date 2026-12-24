import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedJacobian

/-! Four finite differences extract the highest coefficient of the squared trace. -/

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

def traceShift (b : ℝ) (f : ℕ → ℝ) (j : ℕ) := f (j + 1) - b * f j

theorem trace_shift_add (b : ℝ) (f h : ℕ → ℝ) :
    traceShift b (f + h) = traceShift b f + traceShift b h := by
  funext j
  simp only [traceShift, Pi.add_apply]
  ring

def traceMode (u c : ℝ) (j : ℕ) := c * u ^ j

theorem trace_shift_mode (b u c : ℝ) :
    traceShift b (traceMode u c) = traceMode u ((u - b) * c) := by
  funext j
  rw [traceShift, traceMode, traceMode, traceMode, pow_succ]
  ring

def traceFilter (q : ℝ) (f : ℕ → ℝ) :=
  traceShift (q ^ 3) (traceShift (q ^ 2) (traceShift q (traceShift 1 f))) 0

def traceFactor (q : ℝ) :=
  (q ^ 4 - q ^ 3) * (q ^ 4 - q ^ 2) * (q ^ 4 - q) * (q ^ 4 - 1)

theorem trace_factor_pos {q : ℝ} (hq : 1 < q) : 0 < traceFactor q := by
  have h : StrictMono (fun n : ℕ => q ^ n) := pow_right_strictMono₀ hq
  refine mul_pos (mul_pos (mul_pos (sub_pos.mpr (h (show 3 < 4 by decide)))
    (sub_pos.mpr (h (show 2 < 4 by decide)))) ?_) ?_
  · simpa using sub_pos.mpr (h (show 1 < 4 by decide))
  simpa using sub_pos.mpr (h (show 0 < 4 by decide))

theorem trace_filter_value (q a b c : ℝ) {f : ℕ → ℝ}
    (hf : ∀ j, f j = (a + b * q ^ j + c * (q ^ j) ^ 2) ^ 2) :
    traceFilter q f = traceFactor q * c ^ 2 := by
  have he : f = traceMode 1 (a ^ 2) + traceMode q (2 * a * b) +
      traceMode (q ^ 2) (b ^ 2 + 2 * a * c) + traceMode (q ^ 3) (2 * b * c) +
      traceMode (q ^ 4) (c ^ 2) := by
    funext j
    simp only [hf, Pi.add_apply, traceMode, one_pow]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 2 j, Nat.mul_comm 3 j,
      Nat.mul_comm 4 j, pow_mul, pow_mul, pow_mul]
    ring
  rw [he, traceFilter]
  simp only [trace_shift_add, trace_shift_mode, Pi.add_apply, traceMode, pow_zero, sub_self,
    zero_mul, mul_zero, zero_add, mul_one, traceFactor]
  ring

theorem trace_shift_smooth {b : E → ℝ} {f : E → ℕ → ℝ}
    (hb : ContDiffAt ℝ 1 b p) (hf : ∀ j, ContDiffAt ℝ 1 (fun z => f z j) p) (j : ℕ) :
    ContDiffAt ℝ 1 (fun z => traceShift (b z) (f z) j) p :=
  (hf (j + 1)).sub (hb.mul (hf j))

theorem trace_filter_smooth {q : E → ℝ} {f : E → ℕ → ℝ}
    (hq : ContDiffAt ℝ 1 q p) (hf : ∀ j, ContDiffAt ℝ 1 (fun z => f z j) p) :
    ContDiffAt ℝ 1 (fun z => traceFilter (q z) (f z)) p :=
  trace_shift_smooth (hq.pow 3) (trace_shift_smooth (hq.pow 2) (trace_shift_smooth hq
    (trace_shift_smooth (contDiffAt_const (c := (1 : ℝ))) hf))) 0

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

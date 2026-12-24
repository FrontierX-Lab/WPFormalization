import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTraceHamilton

/-! Directional differentiation of the five-term trace filter at fixed waist. -/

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

open scoped MatrixGroups UpperHalfPlane ComplexConjugate Real
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open Function.Periodic
local notation "I₀" => Complex.I
local notation "SL₂" => SL(2, ℝ)

open SmoothCurves WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}
    {v : E → BorderedWP.MarkedRepresentation P L}

local notation "e₀" => horizontal (WP.dimension g n)
local notation "r₀" => SmoothCurves.rotation (WP.dimension g n) (horizontal (WP.dimension g n))

theorem filter_velocity {q : E → ℝ} {f : E → ℕ → ℝ} (hq : ContDiffAt ℝ 1 q p)
    (hf : ∀ k, ContDiffAt ℝ 1 (fun z => f z k) p)
    {w : E} (hw : fderiv ℝ q p w = 0) :
    fderiv ℝ (fun z => traceFilter (q z) (f z)) p w =
      traceFilter (q p) (fun j => fderiv ℝ (fun z => f z j) p w) := by
  have h₀ : ContDiffAt ℝ 1 (fun _ : E => (1 : ℝ)) p := contDiffAt_const
  have hw₀ : fderiv ℝ (fun _ : E => (1 : ℝ)) p w = 0 := by simp
  have h₁ := trace_shift_smooth h₀ hf
  have h₂ := trace_shift_smooth hq h₁
  have h₃ := trace_shift_smooth (hq.pow 2) h₂
  unfold traceFilter
  rw [shift_velocity (hq.pow 3) h₃ (fixed_power hq hw 3)]
  simp only [shift_velocity (hq.pow 2) h₂ (fixed_power hq hw 2), shift_velocity hq h₁ hw,
    shift_velocity h₀ hf hw₀]

theorem weighted_velocity {q f : E → ℝ} (hq : ContDiffAt ℝ 1 q p)
    (hf : ContDiffAt ℝ 1 f p) {w : E} (hw : fderiv ℝ q p w = 0) (k : ℕ) :
    fderiv ℝ (fun z => (q z ^ k) ^ 2 * f z) p w =
      (q p ^ k) ^ 2 * fderiv ℝ f p w := by
  have ht := (((hq.pow k).pow 2).differentiableAt one_ne_zero).hasFDerivAt.mul
    (hf.differentiableAt one_ne_zero).hasFDerivAt
  change fderiv ℝ ((fun z => (q z ^ k) ^ 2) * f) p w = _
  rw [ht.fderiv]
  simp [fixed_power (hq.pow k) (fixed_power hq hw k) 2]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRawJacobian

/-! The Hamiltonian direction of the waist trace fixes the filter scale. -/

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

def waistHamilton (D : ReferencePants G P g) (u : V → Raw) (x : V) (j : Fin d₀) : V :=
  let A := fderiv ℝ (waistRead D j ∘ u) x
  A e₀ • r₀ - A r₀ • e₀

theorem trace_area_direction (j : Fin d₀) :
    fderiv ℝ (twistRead F j ∘ u) x (waistHamilton D u x j) = traceArea F u x j := by
  simp only [waistHamilton, map_sub, map_smul, smul_eq_mul, traceArea]

include F in
theorem fixed_waist (h : SmoothTraces u x) (j : Fin d₀) :
    fderiv ℝ (cuff D j ∘ (Z₀)) x (waistHamilton D u x j) = 0 := by
  have hl : 0 < cuff D j (toMarkedClass (u x)) :=
    ((F.chart _).property j).trans_eq (chart_length F _ j)
  have hn := mul_pos zero_lt_two (Real.sinh_pos_iff.mpr hl)
  apply (mul_eq_zero.mp _).resolve_left hn.ne'
  rw [← waist_velocity F h]
  simp only [waistHamilton, map_sub, map_smul, smul_eq_mul, mul_comm, sub_self]

theorem fixed_power {q : E → ℝ} (hq : ContDiffAt ℝ 1 q p)
    {w : E} (hw : fderiv ℝ q p w = 0) (k : ℕ) :
    fderiv ℝ (fun z => q z ^ k) p w = 0 := by
  have ht := (hasDerivAt_pow k (q p)).comp_hasFDerivAt p
    (hq.differentiableAt one_ne_zero).hasFDerivAt
  change fderiv ℝ ((fun s => s ^ k) ∘ q) p w = _
  rw [ht.fderiv]
  simp [hw]

theorem shift_velocity {b : E → ℝ} {f : E → ℕ → ℝ} (hb : ContDiffAt ℝ 1 b p)
    (hf : ∀ k, ContDiffAt ℝ 1 (fun z => f z k) p)
    {w : E} (hw : fderiv ℝ b p w = 0) (k : ℕ) :
    fderiv ℝ (fun z => traceShift (b z) (f z) k) p w =
      traceShift (b p) (fun j => fderiv ℝ (fun z => f z j) p w) k := by
  have hf' j := ((hf j).differentiableAt one_ne_zero).hasFDerivAt
  have ht := (hf' (k + 1)).sub ((hb.differentiableAt one_ne_zero).hasFDerivAt.mul (hf' k))
  unfold traceShift
  change fderiv ℝ ((fun z => f z (k + 1)) - b * fun z => f z k) p w = _
  rw [ht.fderiv]
  simp [hw]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

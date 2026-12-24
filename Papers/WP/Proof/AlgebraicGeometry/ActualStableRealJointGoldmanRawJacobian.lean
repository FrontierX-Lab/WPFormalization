import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRawVelocity

/-! The oriented Jacobian of an actual unnormalized trace family. -/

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

def traceArea (u : V → Raw) (x : V) (j : Fin d₀) : ℝ :=
  let D₁ := fderiv ℝ (waistRead D j ∘ u) x
  let D₂ := fderiv ℝ (twistRead F j ∘ u) x
  D₁ e₀ * D₂ r₀ - D₁ r₀ * D₂ e₀

def traceScale (v : Raw) (j : Fin d₀) : ℝ :=
  4 * Real.sinh (cuff D j (toMarkedClass v)) * twistRead F j v

theorem scale_pos (v : Raw) (j : Fin d₀) : 0 < traceScale F v j := by
  have hl : 0 < cuff D j (toMarkedClass v) :=
    ((F.chart _).property j).trans_eq (chart_length F _ j)
  exact mul_pos (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hl)) (twist_positive F j v)

theorem trace_jacobian_sum (h : SmoothTraces u x) :
    fnJacobian (intrinsicFN F) (Z₀) x =
      ∑ j, traceArea F u x j / traceScale F (u x) j := by
  apply Finset.sum_congr rfl
  intro j _
  have hl : 0 < cuff D j (toMarkedClass (u x)) :=
    ((F.chart _).property j).trans_eq (chart_length F _ j)
  have hs := Real.sinh_pos_iff.mpr hl
  have ht := twist_positive F j (u x)
  unfold traceArea traceScale angleVelocity dir
  simp only [Function.comp_apply, waist_velocity F h, twist_velocity F h]
  field_simp
  ring

theorem line_trace_area (h : SmoothTraces u x) (j : Fin d₀) (hd : d₀ = 1) :
    traceArea F u x j = traceScale F (u x) j * fnJacobian (intrinsicFN F) (Z₀) x := by
  rw [trace_jacobian_sum F h]
  have hz : (Finset.univ : Finset (Fin d₀)) = {j} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  rw [hz, Finset.sum_singleton, mul_div_cancel₀ _ (scale_pos F (u x) j).ne']

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

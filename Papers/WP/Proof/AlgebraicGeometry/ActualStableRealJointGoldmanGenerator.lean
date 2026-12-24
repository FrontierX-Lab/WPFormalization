import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanProduct

/-! The physical unit generator and exact diagonal derivative in the trace metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Goldman



def unit : Mat := !![(1:ℝ)/2,0;0,-(1:ℝ)/2]

def generator (A : SL₂) := act (proj A) unit

theorem unit_norm : trace unit unit = 1 := by
  norm_num [unit,trace,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

theorem generator_norm (A : SL₂) : trace (generator A) (generator A) = 1 := by
  rw [generator,trace_act,unit_norm]

theorem unit_fix (t : ℝ) : act (proj (axialDiagonal t)) unit = unit := by
  have hc : (axialDiagonal t).val * unit = unit * (axialDiagonal t).val := by
    rw [WP.Geometry.HyperbolicCollar.diagonal_val]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unit,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  rw [act_proj,hc,mul_assoc,mul_inv,mul_one]

theorem generator_fix (A : SL₂) (t : ℝ) :
    act (physicalAxisTranslation A t) (generator A) = generator A := by
  change act (proj (A * axialDiagonal t * A⁻¹)) _ = _
  rw [generator,← act_mul,← map_mul,inv_mul_cancel_right,map_mul,act_mul,unit_fix]

theorem diag_jet {l : ℝ → ℝ} {d : ℝ} (h : HasDerivAt l d 0) :
    Jet (fun t => proj (axialDiagonal (l t))) (d • unit) := by
  refine ⟨fun t => axialDiagonal (l t),Eventually.of_forall fun _ => rfl,fun i j => ?_⟩
  change HasDerivAt (fun t => (axialDiagonal (l t)).val i j)
    ((d • unit * (axialDiagonal (l 0)).val) i j) 0
  have he : (d • unit) * (axialDiagonal (l 0)).val =
      !![Real.exp (l 0 / 2) * (d / 2),0;0,(Real.exp (l 0 / 2))⁻¹ * -(d / 2)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unit,WP.Geometry.HyperbolicCollar.diagonal_val,Matrix.mul_apply,Fin.sum_univ_two] <;>
      ring
  rw [he]
  simp only [WP.Geometry.HyperbolicCollar.diagonal_val]
  fin_cases i <;> fin_cases j
  · exact (h.div_const 2).exp
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have hh := (h.div_const 2).neg.exp
    simp only [Pi.neg_apply,Real.exp_neg] at hh
    exact hh

theorem axis_jet (A : SL₂) : Jet (physicalAxisTranslation A) (generator A) := by
  have h := ((Jet.const (proj A)).mul (diag_jet (hasDerivAt_id' (0 : ℝ)))).mul
    (Jet.const (proj A)⁻¹)
  simp only [one_smul,zero_add,map_zero,add_zero] at h
  apply h.congr
  refine Eventually.of_forall fun t => ?_
  change proj A * proj (axialDiagonal t) * (proj A)⁻¹ = proj (A * axialDiagonal t * A⁻¹)
  rw [map_mul,map_mul,map_inv]

theorem axis_at_zero (A : SL₂) : physicalAxisTranslation A 0 = 1 := by
  have hz : axialDiagonal 0 = 1 := by
    apply Subtype.ext
    rw [WP.Geometry.HyperbolicCollar.diagonal_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  change proj (A * axialDiagonal 0 * A⁻¹) = 1
  rw [hz,mul_one,mul_inv_cancel,map_one]

end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

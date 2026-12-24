import Papers.WP.Proof.Spectral.RegularizedVariationComponents.PoleKernel
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped BigOperators MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.RegularizedVariation
open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

lemma unitary_trace_norm_bound (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U∈Matrix.unitaryGroup (Fin n) ℂ) : ‖U.trace‖≤(n : ℝ) := by
  change ‖∑i : Fin n,U i i‖≤(n : ℝ)
  calc
    _ ≤ ∑i : Fin n,‖U i i‖ := norm_sum_le _ _
    _ ≤ ∑_i : Fin n,(1 : ℝ) := Finset.sum_le_sum (fun i _=>entry_norm_bound_of_unitary hU i i)
    _ = _ := by simp

lemma unitary_trace_real_bounds (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U∈Matrix.unitaryGroup (Fin n) ℂ) :
    -(n : ℝ)≤U.trace.re ∧ U.trace.re≤(n : ℝ) :=
  abs_le.mp ((Complex.abs_re_le_norm _).trans (unitary_trace_norm_bound n U hU))

/-- Every cusp count, including zero. Unitarity alone gives the exact source
threshold real-coefficient interval [-n/2,0]; no desired spectral bound is a field. -/
theorem unitary_threshold_coefficient_bounds (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U∈Matrix.unitaryGroup (Fin n) ℂ) :
    -(n : ℝ)/2≤(-(((n : ℂ)-U.trace)/4)).re ∧
      (-(((n : ℂ)-U.trace)/4)).re≤0 := by
  have hb:=unitary_trace_real_bounds n U hU
  have he : (-(((n : ℂ)-U.trace)/4)).re=-((n : ℝ)-U.trace.re)/4 := by
    norm_num [Complex.div_re]
    ring
  rw [he]
  constructor <;>linarith

lemma unitary_involution_trace_im_zero (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U∈Matrix.unitaryGroup (Fin n) ℂ) (hInv : U*U=1) : U.trace.im=0 := by
  have hs : star U=U := by
    calc
      star U=star U*1 := by rw [mul_one]
      _ = star U*(U*U) := by rw [hInv]
      _ = (star U*U)*U := by rw [mul_assoc]
      _ = U := by rw [Unitary.star_mul_self_of_mem hU,one_mul]
  have ht:=congrArg Matrix.trace hs
  change U.conjTranspose.trace=U.trace at ht
  rw [Matrix.trace_conjTranspose] at ht
  have hi:=congrArg Complex.im ht
  change -U.trace.im=U.trace.im at hi
  linarith

/-- Involution additionally supplies reality, as required for an actual
signed threshold atom. Every n, including zero, is retained. -/
theorem unitary_involution_threshold_atom_bounds (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U∈Matrix.unitaryGroup (Fin n) ℂ) (hInv : U*U=1) :
    (-(((n : ℂ)-U.trace)/4)).im=0 ∧
      -(n : ℝ)/2≤(-(((n : ℂ)-U.trace)/4)).re ∧
      (-(((n : ℂ)-U.trace)/4)).re≤0 := by
  refine ⟨?_,unitary_threshold_coefficient_bounds n U hU⟩
  have hi:=unitary_involution_trace_im_zero n U hU hInv
  norm_num [Complex.div_im,Complex.sub_im,hi]

/-- INTERNAL normal-source consumer on the SAME computed actual scattering
matrix of Heat5. The independent classical critical-line unitarity is an
EXPLICIT ordinary property premise, not supplied or proved here. Normal E
identification is retained; no fake arbitrary trace is substituted. -/
theorem actual_scattering_threshold_coefficient_bounds
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (_hE : EisensteinIdentification Γ C E)
    (hU : scatteringMatrix Γ C E (1/2)∈Matrix.unitaryGroup (Fin C.count) ℂ) :
    -(C.count : ℝ)/2≤
      (-(((C.count : ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)).re ∧
    (-(((C.count : ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)).re≤0 :=
  unitary_threshold_coefficient_bounds C.count (scatteringMatrix Γ C E (1/2)) hU

/-- SAME actual computed coefficient, including its reality. The standard
scattering unitarity and involution remain explicit unproduced classical
properties, independent of the OWN total-variation estimate. -/
theorem actual_scattering_threshold_atom_bounds
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (_hE : EisensteinIdentification Γ C E)
    (hU : scatteringMatrix Γ C E (1/2)∈Matrix.unitaryGroup (Fin C.count) ℂ)
    (hInv : scatteringMatrix Γ C E (1/2)*scatteringMatrix Γ C E (1/2)=1) :
    (-(((C.count : ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)).im=0 ∧
      -(C.count : ℝ)/2≤
        (-(((C.count : ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)).re ∧
      (-(((C.count : ℂ)-(scatteringMatrix Γ C E (1/2)).trace)/4)).re≤0 :=
  unitary_involution_threshold_atom_bounds C.count (scatteringMatrix Γ C E (1/2)) hU hInv

end WP.V5.Stage1.RegularizedVariation

import Papers.WP.Proof.Geometry.MargulisFrame
import Papers.WP.Proof.Geometry.SmallDiagonalDiscrete

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicMargulis
open HyperbolicModel HyperbolicModel.Axial Classification AxisClassification
open HyperbolicCollar

/-- Nonzero trace suffices for the hyperbolic discrete conjugation proof. -/
theorem commute_hyperbolic_of_trace_bounds_of_trace_ne_zero (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] (hTrace : ∀ C ∈ Γ, Matrix.trace C.val ≠ 0)
    (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (hhyper : 2 < |Matrix.trace A.val|)
    (htrace : (Matrix.trace A.val)^2 - 4 ≤ 4/15)
    (hcomm : |Matrix.trace (A*B*A⁻¹*B⁻¹).val - 2| < 16/225) : Commute A B := by
  obtain ⟨P, hP⟩ := normal_form A hhyper
  let Γ' := conjugatedGroup Γ P
  let : DiscreteTopology Γ' := conjugatedGroup_discrete Γ P
  let A' := inFrame P A
  let B' := inFrame P B
  have hform : A'=diagonal (traceLength A) ∨ A'= -diagonal (traceLength A) := by
    rcases hP with h | h
    · left
      change inFrame P A = _
      conv_lhs => rw [h, inFrame_conjugate]
    · right
      change inFrame P A = _
      conv_lhs => rw [h, inFrame_neg, inFrame_conjugate]
  have hb : A' 0 1 = 0 := by
    rcases hform with h | h <;> rw [h] <;> norm_num [diagonal_val]
  have hc : A' 1 0 = 0 := by
    rcases hform with h | h <;> rw [h] <;> norm_num [diagonal_val]
  have ht' : Matrix.trace A'.val = Matrix.trace A.val := trace_inFrame P A
  have hdiff : A' 0 0 ≠ A' 1 1 := by
    intro he
    have hd := A'.property
    rw [Matrix.det_fin_two, hb, hc, ← he] at hd
    have ht : 2 < |A' 0 0 + A' 1 1| := by
      simpa only [← ht', Matrix.trace_fin_two] using hhyper
    rw [← he] at ht
    nlinarith [sq_abs (A' 0 0 + A' 0 0)]
  have htrace' : (Matrix.trace A'.val)^2 - 4 ≤ 4/15 := by rwa [ht']
  have hcomm' : |Matrix.trace (A'*B'*A'⁻¹*B'⁻¹).val - 2| < 16/225 := by
    change |Matrix.trace (inFrame P A*inFrame P B*(inFrame P A)⁻¹*(inFrame P B)⁻¹).val-2| < _
    rwa [inFrame_commutator, trace_inFrame]
  obtain ⟨hq, hr⟩ := diagonal_contraction_of_trace_bounds A' B' hb hc htrace' hcomm'
  apply commute_of_inFrame P A B
  have hTrace' (C : SL(2, ℝ)) (hC : C ∈ Γ') : Matrix.trace C.val ≠ 0 := by
    have hT := hTrace (P*C*P⁻¹) hC
    rwa [trace_conjugate] at hT
  exact commute_of_small_diagonal_of_trace_ne_zero Γ' hTrace' A' B'
    (inFrame_mem Γ P A hA)
    (inFrame_mem Γ P B hB) hb hc hdiff hq hr

/-- A hyperbolic element with the proved small trace bounds commutes with
its companion, by the genuine SL normal form and discrete conjugation iteration. -/
theorem commute_hyperbolic_of_trace_bounds (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (hhyper : 2 < |Matrix.trace A.val|)
    (htrace : (Matrix.trace A.val)^2 - 4 ≤ 4/15)
    (hcomm : |Matrix.trace (A*B*A⁻¹*B⁻¹).val - 2| < 16/225) : Commute A B :=
  commute_hyperbolic_of_trace_bounds_of_trace_ne_zero Γ (trace_ne_zero_of_free Γ)
    A B hA hB hhyper htrace hcomm

/-- The hyperbolic case at the original half-unit geometric threshold. -/
theorem commute_hyperbolic_of_small_displacement_I (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A B : SL(2, ℝ))
    (hA : A ∈ Γ) (hB : B ∈ Γ) (hhyper : 2 < |Matrix.trace A.val|)
    (hdA : dist UpperHalfPlane.I (A • UpperHalfPlane.I) < 1/2)
    (hdB : dist UpperHalfPlane.I (B • UpperHalfPlane.I) < 1/2) : Commute A B :=
  commute_hyperbolic_of_trace_bounds Γ A B hA hB hhyper
    (trace_square_bound_of_displacement A hdA).le
    (trace_defect_lt_of_displacement A B (abs_trace_ge_two_of_mem Γ A hA)
      (abs_trace_ge_two_of_mem Γ B hB) hdA hdB)

end WP.Geometry.HyperbolicMargulis

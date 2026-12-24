import Papers.WP.Proof.Geometry.HyperbolicClassification
import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut
import Papers.WP.Proof.Geometry.CollarEndpointMatrix
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The actual first variation under one physical axial insertion has a
symmetric trace pairing. Reversing the crossing sign reverses the derivative. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (diagonal_val)

private theorem trace_axial_insert (P B : SL(2,ℝ)) (t : ℝ) :
    Matrix.trace (P * diagonal t * P⁻¹ * B : SL(2,ℝ)).val =
      Real.exp (t/2) * (P⁻¹ * B * P : SL(2,ℝ)).val 0 0 +
        Real.exp (-t/2) * (P⁻¹ * B * P : SL(2,ℝ)).val 1 1 := by
  have h : (P * diagonal t * P⁻¹ * B : SL(2,ℝ)) =
      P * (diagonal t * (P⁻¹ * B * P)) * P⁻¹ := by group
  rw [h,trace_conjugate,Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_fin_two]
  rw [diagonal_val]
  simp [Matrix.mul_apply,Fin.sum_univ_two,Real.exp_neg,neg_div]

private theorem trace_axial_insert_zero (P B : SL(2,ℝ)) :
    Matrix.trace (P * diagonal 0 * P⁻¹ * B : SL(2,ℝ)).val = Matrix.trace B.val := by
  rw [trace_axial_insert]
  rw [show (0:ℝ)/2=0 by norm_num,show -(0:ℝ)/2=0 by norm_num,Real.exp_zero,one_mul,one_mul,
    ← Matrix.trace_fin_two]
  rw [show (P⁻¹ * B * P : SL(2,ℝ)) = P⁻¹ * B * (P⁻¹)⁻¹ by rw [inv_inv],trace_conjugate]

private theorem hasDerivAt_trace_axial_insert (P B : SL(2,ℝ)) :
    HasDerivAt (fun t : ℝ => Matrix.trace (P * diagonal t * P⁻¹ * B : SL(2,ℝ)).val)
      (((P⁻¹ * B * P : SL(2,ℝ)).val 0 0 - (P⁻¹ * B * P : SL(2,ℝ)).val 1 1) / 2) 0 := by
  let M := (P⁻¹ * B * P : SL(2,ℝ)).val
  have hp0 : HasDerivAt (fun t : ℝ => t/2) (1/2) 0 :=
    (hasDerivAt_id (0:ℝ)).div_const 2
  have hp : HasDerivAt (fun t : ℝ => Real.exp (t/2)) (1/2) 0 := by
    convert hp0.exp using 1
    norm_num
  have hn0 : HasDerivAt (fun t : ℝ => -t/2) (-1/2) 0 :=
    (hasDerivAt_id (0:ℝ)).neg.div_const 2
  have hn : HasDerivAt (fun t : ℝ => Real.exp (-t/2)) (-1/2) 0 := by
    convert hn0.exp using 1
    norm_num
  have he : (fun t : ℝ => Matrix.trace (P * diagonal t * P⁻¹ * B : SL(2,ℝ)).val) =
      (fun t : ℝ => Real.exp (t/2) * M 0 0 + Real.exp (-t/2) * M 1 1) :=
    funext (trace_axial_insert P B)
  rw [he]
  convert (hp.mul_const (M 0 0)).add (hn.mul_const (M 1 1)) using 1
  ring

/-- Literal length derivative of one physical positive axial insertion.
The two axes appear in one trace-symmetric coefficient. -/
theorem hasDerivAt_actual_axial_insert_length
    (P Q : SL(2,ℝ)) (L M : ℝ) (hL : 0 < L) (hM : 0 < M) :
    let A := P * diagonal L * P⁻¹
    let B := Q * diagonal M * Q⁻¹
    HasDerivAt (fun t : ℝ => translationLength (P * diagonal t * P⁻¹ * B))
      ((Matrix.trace (A*B : SL(2,ℝ)).val - Matrix.trace A.val * Matrix.trace B.val / 2) /
        (2 * Real.sinh (L/2) * Real.sinh (M/2))) 0 := by
  let A := P * diagonal L * P⁻¹
  let B := Q * diagonal M * Q⁻¹
  let tr (t : ℝ) := Matrix.trace (P * diagonal t * P⁻¹ * B : SL(2,ℝ)).val
  let B' := (P⁻¹ * B * P : SL(2,ℝ)).val
  have hTr : HasDerivAt tr ((B' 0 0-B' 1 1)/2) 0 := hasDerivAt_trace_axial_insert P B
  have hTr0 : tr 0 = 2 * Real.cosh (M/2) :=
    (trace_axial_insert_zero P B).trans (by rw [show B = Q * diagonal M * Q⁻¹ from rfl,
      trace_conjugate,trace_diagonal])
  have hCosh : 1 < Real.cosh (M/2) := Real.one_lt_cosh.mpr (ne_of_gt (half_pos hM))
  have hAr : 1 < tr 0 / 2 := by rw [hTr0]; linarith
  have hRoot : √((tr 0/2)^2-1) = Real.sinh (M/2) := by
    rw [hTr0,show 2 * Real.cosh (M/2) / 2 = Real.cosh (M/2) by ring]
    have he : Real.cosh (M/2)^2 - 1 = Real.sinh (M/2)^2 := by
      linarith only [Real.cosh_sq_sub_sinh_sq (M/2)]
    rw [he,Real.sqrt_sq_eq_abs,abs_of_pos (Real.sinh_pos_iff.mpr (half_pos hM))]
  have hProfile := ((Real.hasDerivAt_arcosh hAr).comp 0 (hTr.div_const 2)).const_mul 2
  have hEq : (fun t : ℝ => translationLength (P * diagonal t * P⁻¹ * B)) =ᶠ[𝓝 0]
      (fun t => 2 * Real.arcosh (tr t/2)) := by
    have hNear : ∀ᶠ t in 𝓝 (0:ℝ), 2 < tr t :=
      hTr.continuousAt.eventually (isOpen_Ioi.mem_nhds (show 2 < tr 0 by linarith))
    filter_upwards [hNear] with t ht
    have hPos : 0 < tr t := by linarith
    have ht' : 2 < |Matrix.trace (P * diagonal t * P⁻¹ * B : SL(2,ℝ)).val| := by
      change 2 < |tr t|
      rwa [abs_of_pos hPos]
    rw [translationLength_eq_arcosh _ ht']
    change 2 * Real.arcosh (|tr t|/2) = 2 * Real.arcosh (tr t/2)
    rw [abs_of_pos hPos]
  have hCentered : Matrix.trace (A*B : SL(2,ℝ)).val -
      Matrix.trace A.val * Matrix.trace B.val / 2 =
      Real.sinh (L/2) * (B' 0 0-B' 1 1) := by
    have hB' : Matrix.trace B.val = B' 0 0+B' 1 1 := by
      rw [← Matrix.trace_fin_two]
      change Matrix.trace B.val = Matrix.trace (P⁻¹ * B * P : SL(2,ℝ)).val
      have h := (trace_conjugate B P⁻¹).symm
      rwa [inv_inv] at h
    rw [show A = P * diagonal L * P⁻¹ from rfl,trace_axial_insert,trace_conjugate,
      trace_diagonal,hB',Real.cosh_eq,Real.sinh_eq,show -L / 2 = -(L/2) by ring]
    dsimp only [B']
    ring
  have hS : Real.sinh (L/2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (half_pos hL))
  have hT : Real.sinh (M/2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (half_pos hM))
  have hDeriv := hProfile.congr_of_eventuallyEq hEq
  change HasDerivAt _ (_ / (2 * Real.sinh (L/2) * Real.sinh (M/2))) 0
  rw [hCentered]
  convert hDeriv using 1
  rw [hRoot]
  field_simp

/-- For corresponding opposite crossing signs the actual first physical
length derivatives are negatives of one another. -/
theorem actual_axial_insert_length_reciprocity
    (P Q : SL(2,ℝ)) (L M : ℝ) (hL : 0 < L) (hM : 0 < M) :
    let A := P * diagonal L * P⁻¹
    let B := Q * diagonal M * Q⁻¹
    ∃ k : ℝ,
      HasDerivAt (fun t : ℝ => translationLength (P * diagonal t * P⁻¹ * B)) k 0 ∧
      HasDerivAt (fun t : ℝ => translationLength (Q * diagonal (-t) * Q⁻¹ * A)) (-k) 0 := by
  let A := P * diagonal L * P⁻¹
  let B := Q * diagonal M * Q⁻¹
  let k := (Matrix.trace (A*B : SL(2,ℝ)).val-Matrix.trace A.val*Matrix.trace B.val/2) /
    (2*Real.sinh (L/2)*Real.sinh (M/2))
  refine ⟨k,hasDerivAt_actual_axial_insert_length P Q L M hL hM,?_⟩
  have hSwap := hasDerivAt_actual_axial_insert_length Q P M L hM hL
  change HasDerivAt _
    ((Matrix.trace (B*A : SL(2,ℝ)).val-Matrix.trace B.val*Matrix.trace A.val/2) /
      (2*Real.sinh (M/2)*Real.sinh (L/2))) 0 at hSwap
  have hK : (Matrix.trace (B*A : SL(2,ℝ)).val-Matrix.trace B.val*Matrix.trace A.val/2) /
      (2*Real.sinh (M/2)*Real.sinh (L/2)) = k := by
    dsimp only [k]
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_comm B.val A.val]
    ring
  rw [hK] at hSwap
  have hNeg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0:ℝ)).neg
  have hSwap0 : HasDerivAt (fun t : ℝ => translationLength (Q * diagonal t * Q⁻¹ * A))
      k ((fun t : ℝ => -t) 0) := by simpa only [neg_zero] using hSwap
  convert hSwap0.comp 0 hNeg using 1 <;> first | rfl | simp

open WP.V5.Local.Representation WP.V5.Local.FN

/-- The same crossing derivative relation on the original PSL length and
the repository's actual physical twist-translation maps. -/
theorem actual_PSL_axial_insert_length_reciprocity
    (P Q : SL(2,ℝ)) (L M : ℝ) (hL : 0 < L) (hM : 0 < M) :
    ∃ k : ℝ,
      HasDerivAt (fun t : ℝ => physicalLength
        (physicalAxisTranslation P t * physicalAxisTranslation Q M)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength
        (physicalAxisTranslation Q (-t) * physicalAxisTranslation P L)) (-k) 0 := by
  obtain ⟨k,h₁,h₂⟩ := actual_axial_insert_length_reciprocity P Q L M hL hM
  have hPhysical (T V : SL(2,ℝ)) (t v : ℝ) :
      physicalLength (physicalAxisTranslation T t * physicalAxisTranslation V v) =
        translationLength (T * diagonal t * T⁻¹ * (V * diagonal v * V⁻¹)) := rfl
  exact ⟨k,by simpa only [hPhysical] using h₁,by simpa only [hPhysical] using h₂⟩

#print axioms hasDerivAt_actual_axial_insert_length
#print axioms actual_axial_insert_length_reciprocity
#print axioms actual_PSL_axial_insert_length_reciprocity

end WP.V5.BoundaryRelabelProposal

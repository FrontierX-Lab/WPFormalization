import Papers.WP.Proof.Geometry.DeckCentralizer

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicThin
open HyperbolicMargulis HyperbolicModel HyperbolicModel.Axial Classification
open HyperbolicCollar

theorem offDiagonal_zero_of_commute_diagonal (A B : SL(2, ℝ))
    (hb : A 0 1=0) (hc : A 1 0=0) (hdiff : A 0 0 ≠ A 1 1)
    (hcomm : Commute A B) : B 0 1=0 ∧ B 1 0=0 := by
  have hΔ : A 0 0-A 1 1 ≠ 0 := sub_ne_zero.mpr hdiff
  constructor
  · have h := congrArg (fun M : SL(2, ℝ) => M 0 1) hcomm.eq
    change (A.val*B.val) 0 1=(B.val*A.val) 0 1 at h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hb] at h
    have he : (A 0 0-A 1 1)*B 0 1=0 := by nlinarith
    exact (mul_eq_zero.mp he).resolve_left hΔ
  · have h := congrArg (fun M : SL(2, ℝ) => M 1 0) hcomm.eq
    change (A.val*B.val) 1 0=(B.val*A.val) 1 0 at h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hc] at h
    have he : (A 0 0-A 1 1)*B 1 0=0 := by nlinarith
    exact (mul_eq_zero.mp he).resolve_left hΔ

theorem commute_diagonal_matrices (A B : SL(2, ℝ))
    (hA : A 0 1=0 ∧ A 1 0=0) (hB : B 0 1=0 ∧ B 1 0=0) : Commute A B := by
  show A*B=B*A
  apply Subtype.ext
  change A.val*B.val=B.val*A.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2, mul_comm]

/-- A free actual deck transformation cannot reverse a hyperbolic axis.
Consequently, commuting with a hyperbolic conjugate forces genuine
commutation with the conjugating transformation. -/
theorem commute_of_commute_conjugate_hyperbolic (Γ : Subgroup SL(2, ℝ))
    [IsCancelSMul Γ ℍ] (a b : Γ)
    (hb : 2 < |Matrix.trace (b : SL(2, ℝ)).val|)
    (hcomm : Commute b (a*b*a⁻¹)) : Commute a b := by
  obtain ⟨P,hP⟩ := normal_form (b : SL(2, ℝ)) hb
  let Γ' := conjugatedGroup Γ P
  let : IsCancelSMul Γ' ℍ := conjugatedGroup_free Γ P
  let A := inFrame P (a : SL(2, ℝ))
  let B := inFrame P (b : SL(2, ℝ))
  have hform : B=Axial.diagonal (traceLength b) ∨ B= -Axial.diagonal (traceLength b) := by
    rcases hP with h | h
    · left
      change inFrame P (b : SL(2, ℝ)) = _
      conv_lhs => rw [h, inFrame_conjugate]
    · right
      change inFrame P (b : SL(2, ℝ)) = _
      conv_lhs => rw [h, inFrame_neg, inFrame_conjugate]
  have hB01 : B 0 1=0 := by
    rcases hform with h | h <;> rw [h] <;> norm_num [diagonal_val]
  have hB10 : B 1 0=0 := by
    rcases hform with h | h <;> rw [h] <;> norm_num [diagonal_val]
  have ht : Matrix.trace B.val=Matrix.trace (b : SL(2, ℝ)).val := trace_inFrame P b
  have hdiff : B 0 0 ≠ B 1 1 := by
    intro he
    have hd := B.property
    rw [Matrix.det_fin_two, hB01, hB10, ← he] at hd
    have hh : 2 < |B 0 0+B 1 1| := by simpa only [← ht, Matrix.trace_fin_two] using hb
    rw [← he] at hh
    nlinarith [sq_abs (B 0 0+B 0 0)]
  have hc : Commute B (A*B*A⁻¹) := by
    have h := (hcomm.map Γ.subtype).map (MulAut.conj P⁻¹)
    have hw : inFrame P (((a*b*a⁻¹ : Γ) : SL(2, ℝ))) = A*B*A⁻¹ := by
      change P⁻¹*((a : SL(2, ℝ))*(b : SL(2, ℝ))*(a : SL(2, ℝ))⁻¹)*P = _
      dsimp [A, B, inFrame]
      group
    simp only [MulAut.conj_apply, inv_inv] at h
    change Commute B (inFrame P (((a*b*a⁻¹ : Γ) : SL(2, ℝ)))) at h
    rwa [hw] at h
  obtain ⟨h01,h10⟩ := offDiagonal_zero_of_commute_diagonal B (A*B*A⁻¹) hB01 hB10 hdiff hc
  have hAtrace : Matrix.trace A.val ≠ 0 := trace_ne_zero_of_free Γ' A
    (inFrame_mem Γ P a a.property)
  obtain ⟨hA01,hA10⟩ := diagonal_of_conjugate_diagonal B A hB01 hB10 hdiff hAtrace h01 h10
  apply Subtype.ext
  exact (commute_of_inFrame P a b (commute_diagonal_matrices A B ⟨hA01,hA10⟩ ⟨hB01,hB10⟩)).eq

end WP.Geometry.HyperbolicThin

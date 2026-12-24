import Papers.WP.Proof.Geometry.UpperTriangularDiscreteness

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter

namespace WP.Geometry.HyperbolicThin
open HyperbolicMargulis HyperbolicModel HyperbolicModel.Axial Classification AxisClassification
open HyperbolicCollar

theorem lower_entry_zero_of_commute_unipotent_conjugate (A : SL(2, ℝ))
    (s : ℝ) (hs : s ≠ 0) (hcomm : Commute (unipotent s) (A*unipotent s*A⁻¹)) :
    A 1 0=0 := by
  let K := A*unipotent s*A⁻¹
  have hK : K 1 0= -s*(A 1 0)^2 := by
    change (A.val*(unipotent s).val*Matrix.adjugate A.val) 1 0= _
    norm_num [unipotent, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have he := congrArg (fun g : SL(2, ℝ) => g 0 0) hcomm.eq
  change ((unipotent s).val*K.val) 0 0=(K.val*(unipotent s).val) 0 0 at he
  norm_num [unipotent, Matrix.mul_apply, Fin.sum_univ_two] at he
  have h0 : K 1 0=0 := he.resolve_left hs
  rw [hK] at h0
  have hsq : (A 1 0)^2=0 := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hs)
  nlinarith

/-- A hyperbolic actual deck element cannot normalize the commuting class
of a nontrivial parabolic element: it would contract actual unipotents to
the identity inside a discrete subgroup. -/
theorem not_commute_conjugate_parabolic_hyperbolic (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b : Γ)
    (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|)
    (hb : |Matrix.trace (b : SL(2, ℝ)).val|=2) (hbne : b ≠ 1)
    (hcomm : Commute b (a*b*a⁻¹)) : False := by
  obtain ⟨P,s,hform⟩ := exists_signed_unipotent_frame (b : SL(2, ℝ)) hb
  let Γ' := conjugatedGroup Γ P
  let : DiscreteTopology Γ' := conjugatedGroup_discrete Γ P
  let : IsCancelSMul Γ' ℍ := conjugatedGroup_free Γ P
  let A := inFrame P (a : SL(2, ℝ))
  let B := inFrame P (b : SL(2, ℝ))
  have hA : A ∈ Γ' := inFrame_mem Γ P a a.property
  have hB : B ∈ Γ' := inFrame_mem Γ P b b.property
  have hBne : (⟨B,hB⟩ : Γ') ≠ 1 := by
    intro he
    apply hbne
    apply Subtype.ext
    have h := congrArg (fun g : Γ' => P*(g : SL(2, ℝ))*P⁻¹) he
    convert h using 1 <;> dsimp [B, inFrame] <;> group
  have hs : s ≠ 0 := by
    intro hs
    have hn := nonscalar_of_nontrivial_deck Γ' ⟨B,hB⟩ hBne
    change B 0 0 ≠ B 1 1 ∨ B 0 1 ≠ 0 ∨ B 1 0 ≠ 0 at hn
    change B=unipotent s ∨ B= -unipotent s at hform
    rw [hs, unipotent_zero] at hform
    rcases hform with h | h <;> rw [h] at hn <;> norm_num at hn
  have hc : Commute B (A*B*A⁻¹) := by
    have h := (hcomm.map Γ.subtype).map (MulAut.conj P⁻¹)
    have hw : inFrame P (((a*b*a⁻¹ : Γ) : SL(2, ℝ)))=A*B*A⁻¹ := by
      change P⁻¹*((a : SL(2, ℝ))*(b : SL(2, ℝ))*(a : SL(2, ℝ))⁻¹)*P = _
      dsimp [A,B,inFrame]
      group
    simp only [MulAut.conj_apply, inv_inv] at h
    change Commute B (inFrame P (((a*b*a⁻¹ : Γ) : SL(2, ℝ)))) at h
    rwa [hw] at h
  have hcU : Commute (unipotent s) (A*unipotent s*A⁻¹) := by
    change B=unipotent s ∨ B= -unipotent s at hform
    rcases hform with h | h
    · rwa [h] at hc
    · rw [h] at hc
      simpa only [neg_neg, mul_neg, neg_mul] using hc.neg_left.neg_right
  have hAc : A 1 0=0 := lower_entry_zero_of_commute_unipotent_conjugate A s hs hcU
  have hAh : 2 < |Matrix.trace A.val| := by
    change 2 < |Matrix.trace (inFrame P (a : SL(2, ℝ))).val|
    rwa [trace_inFrame]
  have hUsquare : unipotent (2*s) ∈ Γ' := by
    have h := Γ'.mul_mem hB hB
    have he : B*B=unipotent (2*s) := by
      change B=unipotent s ∨ B= -unipotent s at hform
      rcases hform with h | h
      all_goals rw [h]
      all_goals try rw [neg_mul_neg]
      all_goals apply Subtype.ext
      all_goals change (unipotent s).val*(unipotent s).val=(unipotent (2*s)).val
      all_goals ext i j
      all_goals fin_cases i <;> fin_cases j <;>
        norm_num [unipotent, Matrix.mul_apply, Fin.sum_univ_two]
      all_goals ring
    rwa [he] at h
  have hz := unipotent_zero_of_upper_hyperbolic Γ' A hA hAc hAh (2*s) hUsquare
  exact hs (by linarith)

/-- The actual normalizer conclusion needed for a hyperbolic thin axis,
with no unproved elementary-subgroup or cusp classification input. -/
theorem commute_of_commute_conjugate_period (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b : Γ)
    (ha : 2 < |Matrix.trace (a : SL(2, ℝ)).val|) (hb : b ≠ 1)
    (hc : Commute b (a*b*a⁻¹)) : Commute a b := by
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ b b.property) with h | h
  · exact commute_of_commute_conjugate_hyperbolic Γ a b h hc
  · exact (not_commute_conjugate_parabolic_hyperbolic Γ a b ha h.symm hb hc).elim

end WP.Geometry.HyperbolicThin

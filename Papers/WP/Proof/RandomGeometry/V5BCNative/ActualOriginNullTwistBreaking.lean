import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginTwistBreakingModel
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginBreakingSeparatingTwist

/-! Exact separating FN variations can break a genuine retained-cusp contact tie when
one original site word is fixed and the other moves across the cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Polynomial
open scoped MatrixGroups Polynomial UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal

namespace WP.V5.Brownian.BC

private theorem mixed_scaled_square_avoids (u v w r : ℝ) (hv : v ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (u + v*s + w/s)^2 ≠ r := by
  let p : ℝ[X] := C (v^2) * Polynomial.X^4 + C (2*u*v) * Polynomial.X^3 +
    C (u^2 + 2*v*w - r) * Polynomial.X^2 + C (2*u*w) * Polynomial.X + C (w^2)
  have hc : p.coeff 4 = v^2 := by
    simp only [p,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C]
    norm_num
  have hp : p ≠ 0 := by
    intro he
    rw [he,coeff_zero] at hc
    exact (pow_ne_zero _ hv) hc.symm
  obtain ⟨a,ha⟩ := (finite_setOfPred_isRoot hp).bddAbove
  let s := max 0 a + 1
  have hs : 0 < s := by dsimp only [s]; linarith only [le_max_left (0 : ℝ) a]
  have has : a < s := by dsimp only [s]; linarith only [le_max_right (0 : ℝ) a]
  refine ⟨s,hs,fun he => ?_⟩
  have hFormula : p.eval s = s^2 * ((u + v*s + w/s)^2 - r) := by
    simp only [p,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    field_simp [hs.ne']
    ring
  have hEval : p.IsRoot s := by rw [IsRoot,hFormula,he,sub_self,mul_zero]
  exact has.not_ge (ha hEval)

/-- The actual retained-cusp lower-left square of a transversely moving site
differs from any fixed comparison height at some separating twist amount. -/
theorem actual_origin_separating_twist_null_contact_breaks (P Q B : SL(2, ℝ))
    (hMove : P⁻¹ 1 0 * B 0 1 * Q 1 0 ≠ 0) (r : ℝ) :
    ∃ t : ℝ, ((P⁻¹ * diagonal t * B * (diagonal t)⁻¹ * Q) 1 0)^2 ≠ r := by
  let u := (P⁻¹ 1 0 * B 0 0) * Q 0 0 + (P⁻¹ 1 1 * B 1 1) * Q 1 0
  let v := P⁻¹ 1 0 * B 0 1 * Q 1 0
  let w := P⁻¹ 1 1 * B 1 0 * Q 0 0
  obtain ⟨s,hs,hNe⟩ := mixed_scaled_square_avoids u v w r hMove
  let t := Real.log s
  have hsEq : Real.exp t = s := Real.exp_log hs
  let N := P⁻¹ * diagonal t * B * (diagonal t)⁻¹
  obtain ⟨h₀,h₁⟩ := axial_conjugation_relative_row P B t
  change N 1 0 = _ at h₀
  change N 1 1 = _ at h₁
  have hRow : (N * Q) 1 0 = u + v*s + w/s := by
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,h₀,h₁,hsEq,u,v,w]
    ring
  exact ⟨t,by change ((N * Q) 1 0)^2 ≠ r; rwa [hRow]⟩

set_option maxHeartbeats 2200000 in
-- Both original cusp widths and labels are fixed while the actual moving chamber is conjugated.
/-- The actual marked FN twist breaks the null-contact tie between a fixed site and a transverse
moving site when both the origin and retained cusp lie in the original fixed chamber. -/
theorem actual_origin_null_contact_breaking_fn_twist {R : CofiniteSurfaceGroup}
    {n g : ℕ} {Psys : PeripheralSystem R.val n} {D : ReferencePants R Psys g}
    (F : ClassicalFNCoordinates D) (i : Fin (pantsDimension g n))
    (hSep : SeparatingPresentation.{0} (D.sides i)) (ρ : MarkedRepresentation Psys)
    (C P Q : SL(2, ℝ)) (hC : NormalizesImageAxis ρ.val (D.axis i).deck C)
    (o j : Fin n)
    (hOriginLeft : Psys.generator o ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hTargetLeft : Psys.generator j ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hOrigin : ρ.val.hom (Psys.generator o) =
      (QuotientGroup.mk (C * P * unipotent 1 * (C * P)⁻¹) : PSL2))
    (hTarget : ρ.val.hom (Psys.generator j) =
      (QuotientGroup.mk (C * Q * unipotent 1 * (C * Q)⁻¹) : PSL2))
    (d : componentStabilizer (D.axis i) (D.sides i).left)
    (e : componentStabilizer (D.axis i) (D.sides i).right)
    (A B : SL(2, ℝ))
    (hLeft : (QuotientGroup.mk A : PSL2) =
      (QuotientGroup.mk C⁻¹ : PSL2) * (ρ.val.hom d.val)⁻¹ * (QuotientGroup.mk C : PSL2))
    (hRight : (QuotientGroup.mk B : PSL2) =
      (QuotientGroup.mk C⁻¹ : PSL2) * (ρ.val.hom e.val)⁻¹ * (QuotientGroup.mk C : PSL2))
    (hMove : P⁻¹ 1 0 * B 0 1 * Q 1 0 ≠ 0) :
    ∃ (t : ℝ) (σ : MarkedRepresentation Psys) (N₀ N₁ : SL(2, ℝ)),
      (F.chart (toMarkedClass σ)).val = ((F.chart (toMarkedClass ρ)).val.1,
        fun k => (F.chart (toMarkedClass ρ)).val.2 k + if k = i then t else 0) ∧
      σ.val.hom (Psys.generator o) =
        (QuotientGroup.mk (C * P * unipotent 1 * (C * P)⁻¹) : PSL2) ∧
      σ.val.hom (Psys.generator j) =
        (QuotientGroup.mk (C * Q * unipotent 1 * (C * Q)⁻¹) : PSL2) ∧
      (QuotientGroup.mk N₀ : PSL2) =
        (QuotientGroup.mk (C * P)⁻¹ : PSL2) * (σ.val.hom d.val)⁻¹ *
          (QuotientGroup.mk (C * Q) : PSL2) ∧
      (QuotientGroup.mk N₁ : PSL2) =
        (QuotientGroup.mk (C * P)⁻¹ : PSL2) * (σ.val.hom e.val)⁻¹ *
          (QuotientGroup.mk (C * Q) : PSL2) ∧
      (N₀ 1 0)^2 ≠ (N₁ 1 0)^2 := by
  let N₀ := P⁻¹ * A * Q
  obtain ⟨t,ht⟩ := actual_origin_separating_twist_null_contact_breaks P Q B hMove ((N₀ 1 0)^2)
  obtain ⟨σ,hσ,_⟩ := F.physicalTwists ρ i t
  have hRel : SeparatingTwistRelation (D.sides i) ρ.val σ.val C t := by
    obtain ⟨K,hK | ⟨V,_⟩⟩ := hσ
    · have hTw := hK.2
      have he := actual_twist_translation_eq_of_normalizations K C _ hC.1
        (hTw.1.2.symm.trans hC.2) t
      refine ⟨hC,hTw.2.1,fun k => ?_⟩
      rw [←he]
      exact hTw.2.2 k
    · exact (hSep.1 V.stableLetter V.sideImage).elim
  let N₁ := P⁻¹ * diagonal t * B * (diagonal t)⁻¹ * Q
  refine ⟨t,σ,N₀,N₁,F.actualTwist ρ σ i t hσ,
    (hRel.2.1 ⟨Psys.generator o,hOriginLeft⟩).trans hOrigin,
    (hRel.2.1 ⟨Psys.generator j,hTargetLeft⟩).trans hTarget,?_,?_,ht.symm⟩
  · rw [show N₀ = P⁻¹ * A * Q from rfl]
    simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv,hLeft,hRel.2.1]
    group
  · rw [show N₁ = P⁻¹ * diagonal t * B * (diagonal t)⁻¹ * Q from rfl,hRel.2.2,
      physicalAxisTranslation]
    simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv,hRight]
    group

end WP.V5.Brownian.BC

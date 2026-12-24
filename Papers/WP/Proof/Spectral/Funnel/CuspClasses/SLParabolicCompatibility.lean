import Papers.WP.Proof.Spectral.Funnel.PeripheralClasses.FunnelTwoPeripheralClasses
import Papers.WP.Proof.Geometry.ActualParabolicCuspClasses

/-! Exact SL/PSL compatibility for GENUINE parabolics, including trace-2
lifts and excluding scalar central matrices. No cusp count is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.ActualCuspCountProof
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.Geometry.HyperbolicCusps

lemma sl_scalar_sign (A : SL(2,ℝ)) (h : A.val∈range (Matrix.scalar (Fin 2))) :
    A=1 ∨ A= -1 := by
  obtain ⟨r,hr⟩ := h
  have hr2 : r^2=1 := by
    have hd := congrArg Matrix.det hr
    rw [A.property] at hd
    simpa [Matrix.det_fin_two,Matrix.scalar] using hd
  rcases (sq_eq_one_iff.mp hr2) with he|he
  · left
    apply Subtype.ext
    rw [←hr,he]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.scalar]
  · right
    apply Subtype.ext
    rw [←hr,he]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.scalar]

lemma sl_center_sign (A : SL(2,ℝ)) (h : A∈Subgroup.center SL(2,ℝ)) : A=1 ∨ A= -1 := by
  obtain ⟨r,_,hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
  exact sl_scalar_sign A ⟨r,hr⟩

lemma sl_mk_eq_sign (A B : SL(2,ℝ))
    (h : (QuotientGroup.mk A : PSL2)=QuotientGroup.mk B) : A=B ∨ A= -B := by
  have hc : A⁻¹*B∈Subgroup.center SL(2,ℝ) := QuotientGroup.eq.mp h
  rcases sl_center_sign _ hc with he|he
  · exact Or.inl (inv_mul_eq_one.mp he)
  · right
    have hB : B= -A := by
      calc
        B=A*(A⁻¹*B) := by group
        _=A*(-1) := congrArg (fun a : SL(2,ℝ)=>A*a) he
        _= -A := by apply Subtype.ext; simp
    rw [hB,neg_neg]

lemma isParabolicPSL_mk_iff (A : SL(2,ℝ)) :
    IsParabolicPSL (QuotientGroup.mk A) ↔ A.val.IsParabolic := by
  constructor
  · rintro ⟨B,hB,hp⟩
    rcases sl_mk_eq_sign B A hB with he|he
    · rwa [he] at hp
    · rw [he] at hp
      exact hp.of_neg
  · exact isParabolicPSL_mk A

lemma matrix_parabolic_trace (A : SL(2,ℝ)) (hp : A.val.IsParabolic) :
    |Matrix.trace A.val|=2 := by
  have hd := hp.2
  rw [Matrix.discr_fin_two,A.property] at hd
  rcases le_total 0 (Matrix.trace A.val) with ht|ht
  · rw [abs_of_nonneg ht]
    nlinarith
  · rw [abs_of_nonpos ht]
    nlinarith

lemma sl_parabolic_iff_trace (Delta : Subgroup SL(2,ℝ)) [IsCancelSMul Delta ℍ]
    (a : Delta) (ha : a≠1) : (a : SL(2,ℝ)).val.IsParabolic ↔
      |Matrix.trace (a : SL(2,ℝ)).val|=2 := by
  constructor
  · exact matrix_parabolic_trace a
  · intro ht
    constructor
    · intro hs
      rcases sl_scalar_sign a hs with h|h
      · exact ha (Subtype.ext h)
      · apply ha
        apply IsCancelSMul.right_cancel _ _ UpperHalfPlane.I
        change (a : SL(2,ℝ)) • UpperHalfPlane.I=(1 : SL(2,ℝ)) • UpperHalfPlane.I
        rw [h]
        apply UpperHalfPlane.ext
        simp [UpperHalfPlane.coe_specialLinearGroup_apply]
    · rw [Matrix.discr_fin_two,(a : SL(2,ℝ)).property]
      have hsq := congrArg (fun r : ℝ=>r^2) ht
      rw [sq_abs] at hsq
      nlinarith

lemma lift_parabolic_iff_trace (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    [IsCancelSMul l.group ℍ] (a : l.group) (ha : a≠1) :
    IsParabolicPSL (l.equivalence a : PSL2) ↔
      |Matrix.trace (a : SL(2,ℝ)).val|=2 := by
  rw [←l.projects a,isParabolicPSL_mk_iff]
  exact sl_parabolic_iff_trace l.group a ha

end WP.V5.Spectral.ActualCuspCountProof

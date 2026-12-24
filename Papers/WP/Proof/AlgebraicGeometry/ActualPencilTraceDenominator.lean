import Papers.WP.Proof.AlgebraicGeometry.ActualPencilReducedPresentation

/-! A nonconstant common denominator from the leading trace matrix. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {K ι : Type} [Field K]



variable [Fintype ι] {B : Type} [CommRing B] [Algebra K[X] B]
    {w : ι → ℕ} {b : Basis ι K[X] B}

local notation "τ" => Algebra.traceForm K[X] B

theorem Weighted.trace_injective (h : Weighted w b) : Function.Injective τ := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hf : Fits w b 0 (X • x) := h.reflect _ (by
    rw [map_smul, hx, smul_zero]
    intro i
    exact Bound.zero _ _)
  apply b.repr.injective
  ext1 i
  have hi := hf i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hi
  rw [map_zero, Finsupp.zero_apply]
  by_contra hn
  have := hi (mul_ne_zero X_ne_zero hn)
  rw [natDegree_mul X_ne_zero hn, natDegree_X] at this
  omega

theorem Weighted.denominator (h : Weighted w b) :
    ∃ d : K[X], d.Monic ∧ ¬IsUnit d ∧ Denominator K[X] B d := by
  classical
  have : Module.Free K[X] B := Module.Free.of_basis b
  let M := LinearMap.toMatrix b b.dualBasis τ
  have hM (x : B) : M.mulVec (b.equivFun x) = b.dualBasis.equivFun (τ x) :=
    LinearMap.toMatrix_mulVec_repr _ _ _ _
  have hn : M.det ≠ 0 := by
    intro he
    obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    obtain ⟨x, rfl⟩ := b.equivFun.surjective v
    rw [hM] at hz
    have hx : x = 0 := h.trace_injective (b.dualBasis.equivFun.injective (by
      rw [hz, map_zero, map_zero]))
    exact hv (by rw [hx, map_zero])
  have hd := (monic_mul_leadingCoeff_inv hn).mul monic_X
  refine ⟨_, hd, fun hu => not_isUnit_X (IsUnit.mul_iff.mp hu).2,
    smul_right_injective B hd.ne_zero, h.trace_injective, ?_⟩
  intro y
  let x := b.equivFun.symm (M.adjugate.mulVec (b.dualBasis.equivFun y))
  have hx : τ x = M.det • y := by
    apply b.dualBasis.equivFun.injective
    rw [← hM, map_smul]
    unfold x
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨(C (M.det.leadingCoeff⁻¹) * X) • x, ?_⟩
  rw [map_smul, hx, smul_smul, mul_comm _ M.det, ← mul_assoc]

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent

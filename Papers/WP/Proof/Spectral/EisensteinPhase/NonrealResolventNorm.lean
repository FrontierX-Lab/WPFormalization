import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticPartialResolvent
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The resolvent norm of the genuine self-adjoint partial operator is
controlled by the imaginary part of its spectral parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The literal nonreal inverse bound uses the original partial graph and
requires no statement about a different extension of the operator. -/
theorem actual_nonreal_partial_resolvent_norm_le
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im≠0) (hRes : IsResolventAt A z) (f : H) :
    ‖partialResolvent A z f‖≤ ‖f‖ / |z.im| := by
  obtain ⟨hDom,hEq⟩ := partialResolvent_right A z hRes f
  let u : A.domain := ⟨partialResolvent A z f,hDom⟩
  have hSolve : A u-z • (u:H)=f := hEq
  have hFormal : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have h := hFormal u u
  change ⟪A u,(u:H)⟫_ℂ=⟪(u:H),A u⟫_ℂ at h
  have hReal : (⟪(u:H),A u⟫_ℂ).im=0 := by
    have he := congrArg Complex.im ((inner_conj_symm (𝕜 := ℂ) (A u) (u:H)).trans h)
    simp only [Complex.conj_im] at he
    linarith
  have hSelf : ⟪(u:H),(u:H)⟫_ℂ = ((‖(u:H)‖^2 : ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (map_pow Complex.ofRealHom _ _).symm
  have hIm : (⟪(u:H),f⟫_ℂ).im = -z.im*‖(u:H)‖^2 := by
    rw [←hSolve,inner_sub_right,inner_smul_right,hSelf,
      Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hReal]
    ring
  have hAbs := (Complex.abs_im_le_norm ⟪(u:H),f⟫_ℂ).trans (norm_inner_le_norm (u:H) f)
  rw [hIm,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ‖(u:H)‖)] at hAbs
  have hPos : 0 < |z.im| := abs_pos.mpr hz
  change ‖(u:H)‖≤ ‖f‖ / |z.im|
  by_cases hU : (u:H)=0
  · rw [hU,norm_zero]
    exact div_nonneg (norm_nonneg _) hPos.le
  · have hUpos : 0<‖(u:H)‖ := norm_pos_iff.mpr hU
    apply (le_div_iff₀ hPos).mpr
    apply le_of_mul_le_mul_of_pos_left _ hUpos
    simpa only [pow_two,mul_assoc,mul_comm,mul_left_comm] using hAbs

#print axioms actual_nonreal_partial_resolvent_norm_le

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase

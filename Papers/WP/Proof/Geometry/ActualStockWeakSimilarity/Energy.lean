import Papers.WP.Proof.Geometry.ActualStockWeakSimilarity.L2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.StockWeakSimilarity
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.CuspPointH1
open Set MeasureTheory
open scoped ENNReal _root_.Topology

lemma similarity_inverse_complex (a:ℂ) (ha:a≠0) (p:Plane) :
    Complex.measurableEquivRealProd.symm ((similarity a ha).symm p)=
      a⁻¹*Complex.measurableEquivRealProd.symm p := by
  have h := similarity_complex a ha ((similarity a ha).symm p)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  simpa only [←mul_assoc,inv_mul_cancel₀ ha,one_mul] using congrArg (fun z:ℂ=>a⁻¹*z) h.symm

/-- The actual inverse similarity rotates BOTH complex cotangent
components. Its full norm factor is exactly |a|^-2, before integration. -/
lemma transported_gradient_square (a:ℂ) (ha:a≠0) (gx gy:Plane→ℂ) (p:Plane) :
    ‖transportX a ha gx gy p‖^2+‖transportY a ha gx gy p‖^2 =
      ‖a⁻¹‖^2*(‖gx ((similarity a ha).symm p)‖^2+‖gy ((similarity a ha).symm p)‖^2) := by
  let A:ℂ→L[ℝ]ℂ := Complex.reCLM.smulRight (gx ((similarity a ha).symm p))+
    Complex.imCLM.smulRight (gy ((similarity a ha).symm p))
  have hx : transportX a ha gx gy p =
      A (Complex.measurableEquivRealProd.symm ((similarity a ha).symm (1,0))) := by
    simp only [transportX,A,add_apply,ContinuousLinearMap.smulRight_apply,Complex.reCLM_apply,
      Complex.imCLM_apply,Complex.measurableEquivRealProd_symm_apply]
  have hy : transportY a ha gx gy p =
      A (Complex.measurableEquivRealProd.symm ((similarity a ha).symm (0,1))) := by
    simp only [transportY,A,add_apply,ContinuousLinearMap.smulRight_apply,Complex.reCLM_apply,
      Complex.imCLM_apply,Complex.measurableEquivRealProd_symm_apply]
  rw [hx,hy,similarity_inverse_complex,similarity_inverse_complex]
  change ‖A (a⁻¹*1)‖^2+‖A (a⁻¹*Complex.I)‖^2 = _
  rw [mul_one,WP.V5.Spectral.CuspRadialEnergy.complex_cotangent_norm_rotation,
    Complex.normSq_eq_norm_sq]
  simp only [A,add_apply,ContinuousLinearMap.smulRight_apply,Complex.reCLM_apply,Complex.imCLM_apply,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,one_smul,zero_smul,add_zero,zero_add]

/-- Exact two-dimensional cancellation of the inverse gradient scale and
forward area Jacobian. This holds for arbitrary nonnegative energies;
totalized Bochner integrals or a finite-energy field play no role. -/
theorem actual_similarity_dirichlet_energy (a:ℂ) (ha:a≠0) (gx gy:Plane→ℂ) :
    (∫⁻p in stockDomain a,ENNReal.ofReal (‖transportX a ha gx gy p‖^2+‖transportY a ha gx gy p‖^2)) =
      ∫⁻p in unitDisk,ENNReal.ofReal (‖gx p‖^2+‖gy p‖^2) := by
  have h := (similarity_measurePreserving a ha).lintegral_comp_emb
    (similarity a ha).toHomeomorph.measurableEmbedding
    (fun p=>ENNReal.ofReal (‖transportX a ha gx gy p‖^2+‖transportY a ha gx gy p‖^2))
  rw [←h,lintegral_smul_measure]
  have heq : (fun p=>ENNReal.ofReal (‖transportX a ha gx gy (similarity a ha p)‖^2+
      ‖transportY a ha gx gy (similarity a ha p)‖^2)) =
      (fun p=>ENNReal.ofReal (‖a⁻¹‖^2)*ENNReal.ofReal (‖gx p‖^2+‖gy p‖^2)) := by
    funext p
    rw [transported_gradient_square,ContinuousLinearEquiv.symm_apply_apply,
      ENNReal.ofReal_mul (sq_nonneg _)]
  rw [heq,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,smul_eq_mul,←mul_assoc,
    ←ENNReal.ofReal_mul (sq_nonneg _)]
  have hcancel : ‖a‖^2*‖a⁻¹‖^2=(1:ℝ) := by
    rw [norm_inv,←mul_pow,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha),one_pow]
  rw [hcancel,ENNReal.ofReal_one,one_mul]
end WP.V5.Spectral.StockWeakSimilarity

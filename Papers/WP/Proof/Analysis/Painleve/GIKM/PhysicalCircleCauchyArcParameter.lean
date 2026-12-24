import Papers.WP.Proof.Analysis.Painleve.GIKM.CircleCauchySubtraction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! The same normalized physical circle integral in its analytic angular parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveCauchyActual

open AddCircle Complex Filter MeasureTheory Metric Set
open scoped Interval Topology

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem circleCauchyFactor_ne_zero : cauchyFactor ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

/-- The holomorphic extension of the literal positive angular parameter. -/
def physicalCircleArc (c : ℂ) (R : ℝ) (w : ℂ) : ℂ :=
  c + (R : ℂ) * exp (cauchyFactor * w)

theorem physicalCircleArc_real (c : ℂ) (R t : ℝ) :
    physicalCircleArc c R (t : ℂ) = circleCauchyPoint c R (t : AddCircle (1 : ℝ)) := by
  rw [physicalCircleArc, circleCauchyPoint, fourier_coe_apply]
  simp [cauchyFactor]

theorem physicalCircleArc_hasDerivAt (c : ℂ) (R : ℝ) (w : ℂ) :
    HasDerivAt (physicalCircleArc c R) (cauchyFactor * (physicalCircleArc c R w - c)) w := by
  have h := (((hasDerivAt_id w).const_mul cauchyFactor).cexp.const_mul (R : ℂ)).const_add c
  apply h.congr_deriv
  simp only [physicalCircleArc, id_eq, mul_one, add_sub_cancel_left]
  ring

theorem physicalCircleArc_analytic (c : ℂ) (R : ℝ) (w : ℂ) :
    AnalyticAt ℂ (physicalCircleArc c R) w :=
  analyticAt_const.add (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp))

/-- The endpoint derivative is nonzero at every nondegenerate physical circle point. -/
theorem physicalCircleArc_deriv_ne_zero (c : ℂ) {R : ℝ} (hR : R ≠ 0) (w : ℂ) :
    deriv (physicalCircleArc c R) w ≠ 0 := by
  rw [(physicalCircleArc_hasDerivAt c R w).deriv, physicalCircleArc, add_sub_cancel_left]
  exact mul_ne_zero circleCauchyFactor_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hR) (exp_ne_zero _))

/-- The normalized angular Haar integral is the same oriented full contour
integral in any real interval of length one. -/
theorem physicalCircleCauchy_eq_intervalIntegral (c : ℂ) (R t : ℝ)
    (f : AddCircle (1 : ℝ) → ℂ) (z : ℂ) :
    physicalCircleCauchy c R f z = cauchyFactor⁻¹ * ∫ s in t..t + 1,
      deriv (physicalCircleArc c R) (s : ℂ) * f (s : AddCircle (1 : ℝ)) /
        (physicalCircleArc c R (s : ℂ) - z) := by
  rw [physicalCircleCauchy, offContourCauchyIntegral, AddCircle.integral_haarAddCircle]
  simp only [inv_one, one_smul]
  rw [← AddCircle.intervalIntegral_preimage 1 t, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [(physicalCircleArc_hasDerivAt c R _).deriv, physicalCircleArc_real]
  simp only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ circleCauchyFactor_ne_zero, one_mul]

/-- The scalar coefficient of the normalized circle integral at its central angular point. -/
theorem norm_physicalCircleArc_real_shift (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖physicalCircleArc c R (t : ℂ) - c‖ = R := by
  rw [physicalCircleArc_real, circleCauchyPoint, add_sub_cancel_left, norm_mul, fourier_apply,
    Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hR]

/-- A regular angular chart has an analytic inverse around each actual circle point. -/
theorem exists_physicalCircleArc_inverse (c : ℂ) {R : ℝ} (hR : R ≠ 0) (q : ℝ) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ (physicalCircleArc c R (q : ℂ)) ∧
      (ψ ∘ physicalCircleArc c R) =ᶠ[𝓝 (q : ℂ)] id ∧
      (physicalCircleArc c R ∘ ψ) =ᶠ[𝓝 (physicalCircleArc c R (q : ℂ))] id := by
  have hA := physicalCircleArc_analytic c R (q : ℂ)
  have hN := physicalCircleArc_deriv_ne_zero c hR (q : ℂ)
  exact ⟨hA.hasStrictDerivAt.localInverse _ _ _ hN, hA.analyticAt_localInverse hN,
    hA.hasStrictDerivAt.eventually_left_inverse hN, hA.hasStrictDerivAt.eventually_right_inverse hN⟩

/-- The middle point of a lifted unit interval has no other lift in that interval. -/
theorem physicalCircleArc_eq_center_in_unit_interval (c : ℂ) {R : ℝ} (hR : R ≠ 0)
    {q t : ℝ} (ht : t ∈ Icc (q - 1 / 2) (q + 1 / 2))
    (he : physicalCircleArc c R (t : ℂ) = physicalCircleArc c R (q : ℂ)) : t = q := by
  unfold physicalCircleArc at he
  have hE := mul_left_cancel₀ (ofReal_ne_zero.mpr hR) (add_left_cancel he)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp hE
  have hN : cauchyFactor * (t : ℂ) = cauchyFactor * ((q : ℂ) + (n : ℂ)) := by
    rw [hn]
    unfold cauchyFactor
    ring
  have htN := congrArg Complex.re (mul_left_cancel₀ circleCauchyFactor_ne_zero hN)
  simp only [add_re, ofReal_re, intCast_re] at htN
  have hnR : (-1 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 :=
    ⟨by linarith only [ht.1, htN], by linarith only [ht.2, htN]⟩
  have hnI : (-1 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast hnR.1, by exact_mod_cast hnR.2⟩
  have hz : n = 0 := by omega
  simpa [hz] using htN

/-- Integrability in the full angular Haar measure is preserved by the original unit lift. -/
theorem integrableOn_physicalCircleAngularLift {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Integrable f haarAddCircle) (t : ℝ) :
    IntegrableOn (fun s : ℝ => f (s : AddCircle (1 : ℝ))) (Icc t (t + 1)) := by
  have hV : Integrable f (volume : Measure (AddCircle (1 : ℝ))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    exact hf
  apply (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
  exact (AddCircle.measurePreserving_mk 1 t).integrable_comp_of_integrable hV

end WP.Analysis.PainleveCauchyActual

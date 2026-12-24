import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ClampedResolventMatrix
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ContinuousLowModeWeights

/-! Exact two-sided shift readouts for the localized original spectral trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped CStarAlgebra

namespace WP.V5.Spectral.SchulzeExact

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The square of the common shifted spectral variable applies one copy of
its original inverse to each side of the actual reduced weight. -/
theorem weightedClampedReducedWeight_two_cfc_eq_sandwich
    (R : V →L[ℂ] V) (hR : IsSelfAdjoint R) (a : SmallSpectralValue) (z : RightSpectralParameter) :
    cfc (fun x : ℂ => weightedClampedReducedWeight 2 a z x.re) R =
      R * cfc (fun x : ℂ => clampedReducedWeight a z x.re) R * R := by
  let i : ℂ → ℂ := fun x => (x.re : ℂ)
  let f : ℂ → ℂ := fun x => clampedReducedWeight a z x.re
  have hi : Continuous i := Complex.continuous_ofReal.comp Complex.continuous_re
  have hf : Continuous f := (clampedReducedWeight a z).continuous.comp Complex.continuous_re
  have hId : cfc i R = R := by
    rw [show i = (fun x : ℂ => (x.re : ℂ)) from rfl,
      ← cfc_real_eq_complex (fun t : ℝ => t) hR, cfc_id' ℝ R hR]
  have hEq : (fun x : ℂ => weightedClampedReducedWeight 2 a z x.re) =
      (fun x : ℂ => i x * f x * i x) := by
    funext x
    change (x.re : ℂ)^2 * f x = i x * f x * i x
    dsimp only [i]
    ring
  rw [hEq, cfc_mul (fun x : ℂ => i x * f x) i R (hi.mul hf).continuousOn hi.continuousOn,
    cfc_mul i f R hi.continuousOn hf.continuousOn, hId]

/-- The exact cutoff weights are powers of the original inverse composed
with the original spectral projection. -/
theorem lowModeTest_cfcHomSuperset_eq_pow_mul
    (R : V →L[ℂ] V) (hR : IsSelfAdjoint R) (hRange : spectrum ℝ R ⊆ InverseSpectrumInterval)
    (a : LowEnergyInterval) (n : ℕ) :
    cfcHomSuperset hR hRange (lowModeTest n a) =
      R^n * cfc (p := IsSelfAdjoint) (lowInverseCutoff a.val) R := by
  let I := (ContinuousMap.id ℝ).restrict InverseSpectrumInterval
  have hEq : lowModeTest n a = I^n * lowModeTest 0 a := by
    ext x
    change x.val ^ n * lowInverseCutoff a.val x.val =
      x.val ^ n * (x.val ^ 0 * lowInverseCutoff a.val x.val)
    rw [pow_zero, one_mul]
  have h0 : cfcHomSuperset hR hRange (lowModeTest 0 a) =
      cfc (p := IsSelfAdjoint) (lowInverseCutoff a.val) R := by
    have hC : Continuous (lowInverseCutoff a.val) :=
      Real.smoothTransition.continuous.comp ((continuous_id.sub continuous_const).div_const _)
    rw [cfc_apply _ R hR hC.continuousOn]
    change cfcHom hR _ = cfcHom hR _
    congr 1
    ext x
    change x.val ^ 0 * lowInverseCutoff a.val x.val = lowInverseCutoff a.val x.val
    rw [pow_zero, one_mul]
  rw [hEq, map_mul, map_pow, h0, cfcHomSuperset_id hR hRange]

end WP.V5.Spectral.SchulzeExact

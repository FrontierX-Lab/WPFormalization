import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.ActualRadialCoefficientEnergy
import Papers.WP.Proof.Spectral.Funnel.Energy.RadialConjugation

/-! The period-one Fourier coefficients of the Fermi differential equation. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.FunnelModes

open WP.V5.Stage1.FermiCollar MeasureTheory
open scoped ComplexConjugate

/-- Radial derivative of a function in the literal Fermi coordinates. -/
def radialPartial (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ f p (1, 0)

/-- Angular derivative with the unscaled period-one angle. -/
def angularPartial (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ f p (0, 1)

private lemma partial_contDiff (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (v : ℝ × ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ f p v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma angularPartial_eq_deriv (f : ℝ × ℝ → ℂ) (hf : Differentiable ℝ f)
    (r : ℝ) : (fun t => angularPartial f (r, t)) = deriv (fun t => f (r, t)) := by
  funext t
  have hcurve : HasDerivAt (fun x : ℝ => (r, x)) (0, 1) t := by
    simpa using (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  exact (((hf (r, t)).hasFDerivAt.comp_hasDerivAt t hcurve).deriv).symm

private lemma periodic_deriv_one {g : ℝ → ℂ} (hg : Differentiable ℝ g)
    (hp : Function.Periodic g 1) : Function.Periodic (deriv g) 1 := by
  intro t
  have ht : HasDerivAt (fun x => x + 1) 1 t := (hasDerivAt_id t).add_const 1
  have heq : (fun x => g (x + 1)) = g := funext hp
  have hd := ((hg (t + 1)).hasFDerivAt.comp_hasDerivAt t ht).deriv
  simpa only [Function.comp_def, fderiv_apply_one_eq_deriv, heq] using hd.symm

private lemma coefficient_second_angular (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (r : ℝ) (m : ℤ)
    (hper : ∀ t : ℝ, f (r, t + 1) = f (r, t)) :
    actualCircleCoefficient (fun t => angularPartial (angularPartial f) (r, t)) m =
      -(4 * Real.pi ^ 2 * (m : ℝ) ^ 2) • actualRadialCoefficient f m r := by
  let g : ℝ → ℂ := fun t => f (r, t)
  have hcurve : ContDiff ℝ 2 (fun t : ℝ => (r, t)) :=
    contDiff_const.prodMk contDiff_id
  have hcg : ContDiff ℝ 2 g := hf.comp hcurve
  have hcf' : ContDiff ℝ 1 (angularPartial f) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hgd : Differentiable ℝ g := hcg.differentiable (by norm_num)
  have he := angularPartial_eq_deriv f (hf.differentiable (by norm_num)) r
  have he' := angularPartial_eq_deriv (angularPartial f) (hcf'.differentiable (by simp)) r
  have hper' : deriv g 1 = deriv g 0 := by
    simpa only [zero_add] using periodic_deriv_one hgd hper 0
  have hper0 : g 1 = g 0 := by simpa only [zero_add] using hper 0
  have hdg : ContDiff ℝ 1 (deriv g) :=
    by simpa only [fderiv_apply_one_eq_deriv] using
      (hcg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
        (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ)))
  rw [he', he, actualCircleCoefficient_deriv (deriv g) hdg hper',
    actualCircleCoefficient_deriv g (hcg.of_le (by norm_num)) hper0]
  change _ = -(4 * Real.pi ^ 2 * (m : ℝ) ^ 2) • actualCircleCoefficient g m
  simp only [Complex.real_smul]
  push_cast
  have heI : (Complex.I : ℂ) * Complex.I = -1 := by simp [← pow_two]
  linear_combination
    (4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2 * actualCircleCoefficient g m) * heI

private lemma deriv_coefficient_eq (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ 1 f) (m : ℤ) :
    deriv (actualRadialCoefficient f m) = actualRadialCoefficient (radialPartial f) m := by
  funext r
  exact (hasDerivAt_actualRadialCoefficient f hf m r).deriv

private lemma coefficient_of_scaled_sum
    (g h j : ℝ → ℂ) (hg : Continuous g) (hh : Continuous h) (hj : Continuous j)
    (a b : ℝ) (m : ℤ) :
    actualCircleCoefficient (fun t => g t + a • h t + b • j t) m =
      actualCircleCoefficient g m + a • actualCircleCoefficient h m +
        b • actualCircleCoefficient j m := by
  let w : ℝ → ℂ := fun t => conj (circleMode m t)
  have hw : Continuous w := Complex.continuous_conj.comp (continuous_circleMode m)
  have h₁ : IntervalIntegrable (fun t => w t * g t) volume 0 1 :=
    (hw.mul hg).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun t => (a : ℂ) * (w t * h t)) volume 0 1 :=
    ((hw.mul hh).const_mul (a : ℂ)).intervalIntegrable 0 1
  have h₃ : IntervalIntegrable (fun t => (b : ℂ) * (w t * j t)) volume 0 1 :=
    ((hw.mul hj).const_mul (b : ℂ)).intervalIntegrable 0 1
  unfold actualCircleCoefficient
  change (∫ t in (0 : ℝ)..1, w t * (g t + a • h t + b • j t)) = _
  have heq : (fun t => w t * (g t + a • h t + b • j t)) =
      fun t => w t * g t + (a : ℂ) * (w t * h t) + (b : ℂ) * (w t * j t) := by
    funext t
    simp only [Complex.real_smul]
    ring
  rw [heq, intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂]
  simp only [intervalIntegral.integral_const_mul, Complex.real_smul, w]

/-- The coefficient of the positive Fermi Laplacian of a smooth function
is the corresponding radial differential expression. -/
theorem positive_fermi_laplacian_coefficient (s : ℝ) (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℤ) (r : ℝ)
    (hper : ∀ t : ℝ, f (r, t + 1) = f (r, t)) :
    let a := actualRadialCoefficient f m
    actualCircleCoefficient (fun t => -(radialPartial (radialPartial f) (r, t) +
      (Real.sinh r / Real.cosh r) • radialPartial f (r, t) +
      ((s * Real.cosh r) ^ 2)⁻¹ • angularPartial (angularPartial f) (r, t))) m =
      -deriv (deriv a) r - (Real.sinh r / Real.cosh r) • deriv a r +
        (4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / (s * Real.cosh r) ^ 2) • a r := by
  have hc : ContDiff ℝ (⊤ : ℕ∞) (radialPartial f) := partial_contDiff f hf (1, 0)
  have ha : ContDiff ℝ (⊤ : ℕ∞) (angularPartial f) := partial_contDiff f hf (0, 1)
  have hrr : Continuous (fun t => radialPartial (radialPartial f) (r, t)) :=
    (partial_contDiff _ hc _).continuous.comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (fun t => radialPartial f (r, t)) :=
    hc.continuous.comp (continuous_const.prodMk continuous_id)
  have htt : Continuous (fun t => angularPartial (angularPartial f) (r, t)) :=
    (partial_contDiff _ ha _).continuous.comp (continuous_const.prodMk continuous_id)
  have he := coefficient_of_scaled_sum _ _ _ hrr hr htt
    (Real.sinh r / Real.cosh r) (((s * Real.cosh r) ^ 2)⁻¹) m
  rw [coefficient_second_angular f (hf.of_le (by simp)) r m hper] at he
  have hNeg (g : ℝ → ℂ) :
      actualCircleCoefficient (fun t => -g t) m = -actualCircleCoefficient g m := by
    simp only [actualCircleCoefficient, mul_neg, intervalIntegral.integral_neg]
  dsimp only
  rw [hNeg, he, deriv_coefficient_eq f (hf.of_le (by simp)) m,
    deriv_coefficient_eq (radialPartial f) (hc.of_le (by simp)) m]
  change _ = -actualCircleCoefficient (fun t => radialPartial (radialPartial f) (r, t)) m -
    _ • actualCircleCoefficient (fun t => radialPartial f (r, t)) m +
    _ • actualRadialCoefficient f m r
  simp only [Complex.real_smul]
  push_cast
  simp only [div_eq_mul_inv]
  ring

/-- Project the period-one Fermi Laplacian onto the literal coefficient integral. -/
theorem mode_projection (s β : ℝ) (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℤ) (r : ℝ)
    (hper : ∀ t : ℝ, f (r, t + 1) = f (r, t))
    (hPDE : ∀ t : ℝ,
      radialPartial (radialPartial f) (r, t) +
        (Real.sinh r / Real.cosh r) • radialPartial f (r, t) +
        ((s * Real.cosh r) ^ 2)⁻¹ • angularPartial (angularPartial f) (r, t) =
      (-β) • f (r, t)) :
    let u := actualRadialCoefficient f m;
    -deriv (deriv u) r - (Real.sinh r / Real.cosh r) • deriv u r +
      (4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / (s * Real.cosh r) ^ 2 - β) • u r = 0 := by
  have he := positive_fermi_laplacian_coefficient s f hf m r hper
  dsimp only at he
  simp only [hPDE, neg_smul, neg_neg] at he
  have hscale : actualCircleCoefficient (fun t => β • f (r, t)) m =
      β • actualRadialCoefficient f m r := by
    unfold actualRadialCoefficient actualCircleCoefficient
    simp only [Complex.real_smul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hscale] at he
  dsimp only
  simp only [Complex.real_smul] at he ⊢
  push_cast at he ⊢
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination -he

/-- Project the authentic cusp PDE in logarithmic height to its complete
period-one Fourier equation, including its sign and circumference. -/
theorem cusp_mode_projection_c2_complex (Y : ℝ) (β : ℂ) (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (m : ℤ) (r : ℝ)
    (hper : ∀ t : ℝ, f (r,t+1)=f (r,t))
    (hPDE : ∀ t : ℝ,
      radialPartial (radialPartial f) (r,t)-radialPartial f (r,t) +
        (Y*Real.exp r)^2 • angularPartial (angularPartial f) (r,t) = (-β) • f (r,t)) :
    let a := actualRadialCoefficient f m
    deriv (deriv a) r-deriv a r =
      (((4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2 : ℝ) : ℂ)-β) • a r := by
  dsimp only
  have hF := hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hc : ContDiff ℝ 1 (radialPartial f) := hF.clm_apply contDiff_const
  have ha : ContDiff ℝ 1 (angularPartial f) := hF.clm_apply contDiff_const
  have hSecond (g : ℝ × ℝ → ℂ) (hg : ContDiff ℝ 1 g) (v : ℝ × ℝ) :
      Continuous (fun p => fderiv ℝ g p v) :=
    (hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply continuous_const
  have hrr : Continuous (fun t => radialPartial (radialPartial f) (r,t)) :=
    (hSecond _ hc _).comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (fun t => radialPartial f (r,t)) :=
    hc.continuous.comp (continuous_const.prodMk continuous_id)
  have htt : Continuous (fun t => angularPartial (angularPartial f) (r,t)) :=
    (hSecond _ ha _).comp (continuous_const.prodMk continuous_id)
  have hβ (c : ℂ) :
      actualCircleCoefficient (fun t => c • f (r,t)) m = c • actualRadialCoefficient f m r := by
    unfold actualRadialCoefficient actualCircleCoefficient
    simp only [smul_eq_mul,←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have hsum := coefficient_of_scaled_sum _ _ _ hrr hr htt (-1) ((Y*Real.exp r)^2) m
  have hEq : (fun t => radialPartial (radialPartial f) (r,t) + (-1:ℝ) • radialPartial f (r,t) +
        (Y*Real.exp r)^2 • angularPartial (angularPartial f) (r,t)) =
      fun t => (-β) • f (r,t) := by
    funext t
    rw [neg_smul,one_smul,←sub_eq_add_neg]
    exact hPDE t
  rw [hEq,hβ] at hsum
  rw [coefficient_second_angular f hf r m hper] at hsum
  rw [deriv_coefficient_eq f (hf.of_le (by norm_num)) m,
    deriv_coefficient_eq (radialPartial f) hc m]
  change actualCircleCoefficient (fun t => radialPartial (radialPartial f) (r,t)) m -
      actualCircleCoefficient (fun t => radialPartial f (r,t)) m = _
  simp only [Complex.real_smul,smul_eq_mul] at hsum ⊢
  push_cast at hsum ⊢
  linear_combination -hsum

/-- Project the authentic cusp PDE in logarithmic height to its complete
period-one Fourier equation, including its sign and circumference. -/
theorem cusp_mode_projection_c2 (Y β : ℝ) (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (m : ℤ) (r : ℝ)
    (hper : ∀ t : ℝ, f (r,t+1)=f (r,t))
    (hPDE : ∀ t : ℝ,
      radialPartial (radialPartial f) (r,t)-radialPartial f (r,t) +
        (Y*Real.exp r)^2 • angularPartial (angularPartial f) (r,t) = (-β) • f (r,t)) :
    let a := actualRadialCoefficient f m
    deriv (deriv a) r-deriv a r =
      (4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2-β) • a r := by
  have hComplex (t : ℝ) : radialPartial (radialPartial f) (r,t) - radialPartial f (r,t) +
      (Y*Real.exp r)^2 • angularPartial (angularPartial f) (r,t) = (-(β : ℂ)) • f (r,t) := by
    simpa only [Complex.real_smul,Complex.ofReal_neg,smul_eq_mul] using hPDE t
  simpa only [Complex.real_smul,Complex.ofReal_sub,smul_eq_mul] using
    cusp_mode_projection_c2_complex Y (β : ℂ) f hf m r hper hComplex

/-- Project the authentic cusp PDE in logarithmic height to its complete
period-one Fourier equation, including its sign and circumference. -/
theorem cusp_mode_projection (Y β : ℝ) (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℤ) (r : ℝ)
    (hper : ∀ t : ℝ, f (r,t+1)=f (r,t))
    (hPDE : ∀ t : ℝ,
      radialPartial (radialPartial f) (r,t)-radialPartial f (r,t) +
        (Y*Real.exp r)^2 • angularPartial (angularPartial f) (r,t) = (-β) • f (r,t)) :
    let a := actualRadialCoefficient f m
    deriv (deriv a) r-deriv a r =
      (4*Real.pi^2*(m:ℝ)^2*(Y*Real.exp r)^2-β) • a r :=
  cusp_mode_projection_c2 Y β f (hf.of_le (by simp)) m r hper hPDE

end WP.V5.Spectral.FunnelModes

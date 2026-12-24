import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompactChartLaplacianProduct
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SquareFourierLaplacian

/-! A translated and rescaled physical square has the exact Fourier
symbol for the scaled physical Euclidean Laplacian. -/

noncomputable section
set_option autoImplicit false

open Complex Filter Set
open scoped Topology ContDiff

namespace WP.V5.Spectral.SchulzeExact

def affinePhysicalSquare (c : ℂ) (δ : ℝ) (x : ℝ × ℝ) : ℂ :=
  c + (δ * x.1) • 1 + (δ * x.2) • I

private theorem continuous_affinePhysicalSquare (c : ℂ) (δ : ℝ) :
    Continuous (affinePhysicalSquare c δ) := by
  unfold affinePhysicalSquare
  fun_prop

private theorem chart_affine_line_hasDerivAt (f : ℂ → ℂ) (a c : ℂ) (δ x : ℝ)
    (hf : DifferentiableAt ℝ f (c + (δ * x) • a)) :
    HasDerivAt (fun t : ℝ => f (c + (δ * t) • a))
      (δ • chartDirectionalDerivative a f (c + (δ * x) • a)) x := by
  have hAff : HasDerivAt (fun t : ℝ => c + (δ * t) • a) (δ • a) x := by
    simpa only [mul_one, id_eq] using (((hasDerivAt_id x).const_mul δ).smul_const a).const_add c
  have h := hf.hasFDerivAt.comp_hasDerivAt x hAff
  rw [map_smul] at h
  exact h

private theorem chart_directional_derivative_contDiff (a : ℂ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (chartDirectionalDerivative a f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem continuous_chart_directional_derivative (a : ℂ) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) : Continuous (chartDirectionalDerivative a g) :=
  (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem continuous_chart_laplacian {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f) :
    Continuous (Laplacian.laplacian f) := by
  have hEq : Laplacian.laplacian f = fun z =>
      chartDirectionalDerivative 1 (chartDirectionalDerivative 1 f) z +
      chartDirectionalDerivative I (chartDirectionalDerivative I f) z :=
    funext (fun _ => chart_laplacian_eq_second_directions hf.contDiffAt)
  rw [hEq]
  exact (continuous_chart_directional_derivative 1 (chart_directional_derivative_contDiff 1 hf)).add
    (continuous_chart_directional_derivative I (chart_directional_derivative_contDiff I hf))

/-- The scale enters the physical second derivatives quadratically. On
the same period cell this gives the exact inverse-quadratic chart symbol. -/
theorem affine_physical_square_fourier_symbol (f : ℂ → ℂ) (hF : ContDiff ℝ 2 f)
    (c : ℂ) (δ : ℝ)
    (hF₁ : ∀ t : ℝ, f (affinePhysicalSquare c δ (1,t)) = f (affinePhysicalSquare c δ (0,t)))
    (hF₂ : ∀ t : ℝ, f (affinePhysicalSquare c δ (t,1)) = f (affinePhysicalSquare c δ (t,0)))
    (hD₁ : ∀ t : ℝ,
      chartDirectionalDerivative 1 f (affinePhysicalSquare c δ (1,t)) =
      chartDirectionalDerivative 1 f (affinePhysicalSquare c δ (0,t)))
    (hD₂ : ∀ t : ℝ,
      chartDirectionalDerivative I f (affinePhysicalSquare c δ (t,1)) =
      chartDirectionalDerivative I f (affinePhysicalSquare c δ (t,0))) (n : Fin 2 → ℤ) :
    squareFourierCoeff (fun x => f (affinePhysicalSquare c δ x) +
      (-((2 * Real.pi : ℂ) ^ 2)⁻¹) *
        (δ ^ 2 • Laplacian.laplacian f (affinePhysicalSquare c δ x))) n =
      (1 + (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2) * squareFourierCoeff (f ∘ affinePhysicalSquare c δ) n := by
  let p := affinePhysicalSquare c δ
  let u := f ∘ p
  let d₁ := chartDirectionalDerivative 1 f
  let d₂ := chartDirectionalDerivative I f
  let v₁ (x : ℝ × ℝ) := δ • d₁ (p x)
  let v₂ (x : ℝ × ℝ) := δ • d₂ (p x)
  let w₁ (x : ℝ × ℝ) := δ ^ 2 • chartDirectionalDerivative 1 d₁ (p x)
  let w₂ (x : ℝ × ℝ) := δ ^ 2 • chartDirectionalDerivative I d₂ (p x)
  have hP := continuous_affinePhysicalSquare c δ
  have hU : Continuous u := hF.continuous.comp hP
  have hD₁' : ContDiff ℝ 1 d₁ := chart_directional_derivative_contDiff 1 hF
  have hD₂' : ContDiff ℝ 1 d₂ := chart_directional_derivative_contDiff I hF
  have hW₁ : Continuous w₁ :=
    ((continuous_chart_directional_derivative 1 hD₁').comp hP).const_smul (δ ^ 2)
  have hW₂ : Continuous w₂ :=
    ((continuous_chart_directional_derivative I hD₂').comp hP).const_smul (δ ^ 2)
  have hA (g : ℂ → ℂ) (hg : Differentiable ℝ g) (t x : ℝ) :
      HasDerivAt (fun y => g (p (y,t))) (δ • chartDirectionalDerivative 1 g (p (x,t))) x := by
    simpa only [p,affinePhysicalSquare,add_right_comm] using
      chart_affine_line_hasDerivAt g 1 (c + (δ * t) • I) δ x (hg _)
  have hB (g : ℂ → ℂ) (hg : Differentiable ℝ g) (t x : ℝ) :
      HasDerivAt (fun y => g (p (t,y))) (δ • chartDirectionalDerivative I g (p (t,x))) x := by
    exact chart_affine_line_hasDerivAt g I (c + (δ * t) • 1) δ x (hg _)
  have hu₁ : ∀ t x, HasDerivAt (fun y => u (y,t)) (v₁ (x,t)) x :=
    hA f (hF.differentiable (by norm_num))
  have hu₂ : ∀ t x, HasDerivAt (fun y => u (t,y)) (v₂ (t,x)) x :=
    hB f (hF.differentiable (by norm_num))
  have hv₁ : ∀ t x, HasDerivAt (fun y => v₁ (y,t)) (w₁ (x,t)) x := by
    intro t x
    have h := (hA d₁ (hD₁'.differentiable one_ne_zero) t x).const_smul δ
    rw [smul_smul,← pow_two] at h
    exact h
  have hv₂ : ∀ t x, HasDerivAt (fun y => v₂ (t,y)) (w₂ (t,x)) x := by
    intro t x
    have h := (hB d₂ (hD₂'.differentiable one_ne_zero) t x).const_smul δ
    rw [smul_smul,← pow_two] at h
    exact h
  have hE₁ : ∀ t, v₁ (1,t) = v₁ (0,t) := fun t => congrArg (δ • ·) (hD₁ t)
  have hE₂ : ∀ t, v₂ (t,1) = v₂ (t,0) := fun t => congrArg (δ • ·) (hD₂ t)
  have h := squareFourierCoeff_inverse_quadratic_symbol u v₁ v₂ w₁ w₂ hU hW₁ hW₂
    hu₁ hv₁ hu₂ hv₂ hF₁ hE₁ hF₂ hE₂ n
  have hLap (x : ℝ × ℝ) :
      w₁ x + w₂ x = δ ^ 2 • Laplacian.laplacian f (p x) := by
    rw [chart_laplacian_eq_second_directions hF.contDiffAt,smul_add]
  simp_rw [hLap] at h
  exact h

end WP.V5.Spectral.SchulzeExact

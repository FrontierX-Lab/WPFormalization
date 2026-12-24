import Papers.WP.Proof.Spectral.Huang.AmbientSource.UniformAbelKernel
import Papers.WP.Proof.Spectral.RegularizedHeatSource.AbelHalfLineSine
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! The identity contribution of the original inverse Abel kernel. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.RegularizedHeat

open MeasureTheory MeasureTheory.Measure Set Filter WP.V5.Spectral.DetectorProof
open scoped _root_.Topology

private theorem original_halfLine_inverse_sinh_bound (u : ℝ) (hu : 0 < u) :
    u / Real.sinh (u / 2) ≤ 4 * Real.exp (-(u / 4)) := by
  have hs : u / 4 ≤ Real.sinh (u / 4) := Real.self_le_sinh_iff.mpr (by positivity)
  have hc : Real.exp (u / 4) / 2 ≤ Real.cosh (u / 4) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(u / 4))]
  have hprod : u / 4 * Real.exp (u / 4) ≤ Real.sinh (u / 2) := by
    rw [show u / 2 = 2 * (u / 4) by ring, Real.sinh_two_mul]
    nlinarith [mul_le_mul hs hc (by positivity : 0 ≤ Real.exp (u / 4) / 2)
      (by positivity : 0 ≤ Real.sinh (u / 4))]
  have hp : 0 < Real.sinh (u / 2) := by positivity
  apply (div_le_iff₀ hp).2
  have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * Real.exp (-(u / 4)) by positivity)
  have hExp : Real.exp (-(u / 4)) * Real.exp (u / 4) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    u = (4 * Real.exp (-(u / 4))) * (u / 4 * Real.exp (u / 4)) := by
      calc
        u = u * (Real.exp (-(u / 4)) * Real.exp (u / 4)) := by rw [hExp, mul_one]
        _ = _ := by ring
    _ ≤ _ := h

/-- The first absolute moment is bounded by the zeroth and second moments. -/
private theorem integrable_abel_fourier_first_moment (H : ℝ → ℝ)
    (hH : Integrable H) (hH₂ : Integrable (fun r => ‖H r‖ * r ^ 2)) :
    Integrable (fun r => H r * r) := by
  apply (hH.norm.add hH₂).mono' (hH.aestronglyMeasurable.mul (by fun_prop))
  filter_upwards with r
  change ‖H r * r‖ ≤ ‖H r‖ + ‖H r‖ * r ^ 2
  rw [norm_mul, ← mul_one_add]
  exact mul_le_mul_of_nonneg_left
    (by rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|r|-1), sq_abs r]) (norm_nonneg _)

private theorem original_abel_cosine_hasDerivAt (H : ℝ → ℝ) (hH : Integrable H)
    (hH₁ : Integrable (fun r => H r * r)) (u : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ r : ℝ, H r * Real.cos (r * t))
      (-(∫ r : ℝ, H r * r * Real.sin (r * u))) u := by
  let F : ℝ → ℝ → ℝ := fun t r => H r * Real.cos (r * t)
  let D : ℝ → ℝ → ℝ := fun t r => -(H r * r * Real.sin (r * t))
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) :=
    hH.aestronglyMeasurable.mul (by fun_prop)
  have hi : Integrable (F u) := by
    apply hH.norm.mono' (hmeas u)
    filter_upwards with r
    rw [show F u r = H r * Real.cos (r * u) by rfl, norm_mul, ← mul_one ‖H r‖]
    simpa [Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (r * u)) (norm_nonneg (H r))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (bound := fun r => ‖H r * r‖) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall hmeas) hi
    ((hH₁.aestronglyMeasurable.mul (by fun_prop)).neg) ?_ hH₁.norm ?_
  · simpa [F, D, integral_neg] using hd.2
  · filter_upwards with r t ht
    change ‖-(H r * r * Real.sin (r * t))‖ ≤ ‖H r * r‖
    simp only [Real.norm_eq_abs, abs_neg, abs_mul]
    have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (r * t))
      (show 0 ≤ |H r| * |r| by positivity)
    simpa only [mul_one] using h
  · filter_upwards with r t ht
    have h := (Real.hasDerivAt_cos (r * t)).comp t ((hasDerivAt_id t).const_mul r)
    convert h.const_mul (H r) using 1
    all_goals (dsimp [F, D, Function.comp_def]; try ring)

private theorem original_abel_cosh_root (u : ℝ) (hu : 0 < u) :
    Real.sqrt (Real.cosh u - 1) = Real.sqrt 2 * Real.sinh (u / 2) := by
  have heq : Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by
    have he := Real.cosh_two_mul (u / 2)
    rw [show 2 * (u / 2)=u by ring] at he
    rw [he]
    nlinarith [Real.cosh_sq_sub_sinh_sq (u / 2)]
  rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The radial Abel kernel at the identity is the normalized hyperbolic spectral density. -/
theorem original_abel_diagonal_fourier (f H : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hH : Integrable H)
    (hH₂ : Integrable (fun r => ‖H r‖ * r ^ 2))
    (hInv : ∀ u, (∫ r : ℝ, H r * Real.cos (r * u)) = 2 * Real.pi * f u) :
    radialKernel f 0 = (1 / (4 * Real.pi)) * ∫ r : ℝ, H r * r * Real.tanh (Real.pi * r) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F : ℝ × ℝ → ℝ := fun x => H x.1 * x.1 * (Real.sin (x.1 * x.2) / Real.sinh (x.2 / 2))
  have hH₁ := integrable_abel_fourier_first_moment H hH hH₂
  have hder (u : ℝ) : deriv f u = -(1 / (2 * Real.pi)) * (∫ r : ℝ, H r * r * Real.sin (r * u)) := by
    have hd := original_abel_cosine_hasDerivAt H hH hH₁ u
    rw [show (fun t : ℝ => ∫ r : ℝ, H r * Real.cos (r * t)) =
      (fun t => (2 * Real.pi) * f t) from funext hInv] at hd
    have hm := ((hf.differentiable (by simp)) u).hasDerivAt.const_mul (2 * Real.pi)
    have h := hm.unique hd
    field_simp [Real.pi_ne_zero]
    linarith
  have hB : Integrable (fun u : ℝ => 4 * Real.exp (-(u / 4))) μ := by
    have h := (integrableOn_exp_mul_Ioi (show -(1 / 4:ℝ) < 0 by norm_num) 0).const_mul 4
    convert h using 2
    rw [div_eq_mul_inv]
    ring
  have hProd : Integrable F (volume.prod μ) := by
    have hm : Measurable (fun x : ℝ × ℝ =>
        Real.sin (x.1 * x.2) / Real.sinh (x.2 / 2)) := by fun_prop
    have hmeas : AEStronglyMeasurable F ((volume : Measure ℝ).prod μ) :=
      (hH₁.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).mul
        hm.aestronglyMeasurable
    have hprod : Integrable (fun x : ℝ × ℝ => (‖H x.1‖ * x.1 ^ 2) *
        (4 * Real.exp (-(x.2 / 4)))) (volume.prod μ) :=
      hH₂.mul_prod hB
    apply hprod.mono' hmeas
    have hae : ∀ᵐ x : ℝ × ℝ ∂(volume.prod μ), x.2 ∈ Ioi (0:ℝ) :=
      quasiMeasurePreserving_snd.ae (ae_restrict_mem (μ := volume) measurableSet_Ioi)
    filter_upwards [hae] with x hx
    have hxp : 0 < x.2 := hx
    have hpos : 0 < Real.sinh (x.2 / 2) := by positivity
    have hs : |Real.sin (x.1 * x.2)| ≤ |x.1| * x.2 := by
      simpa [abs_mul, abs_of_pos hxp] using Real.abs_sin_le_abs (x := x.1 * x.2)
    have hs' : |Real.sin (x.1 * x.2)| / Real.sinh (x.2 / 2)
        ≤ |x.1| * (4 * Real.exp (-(x.2 / 4))) := by
      calc
        _ ≤ (|x.1| * x.2) / Real.sinh (x.2 / 2) := by gcongr
        _ = |x.1| * (x.2 / Real.sinh (x.2 / 2)) := by ring
        _ ≤ _ := by gcongr; exact original_halfLine_inverse_sinh_bound x.2 hxp
    simp only [F, norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      _ ≤ |H x.1| * |x.1| * (|x.1| * (4 * Real.exp (-(x.2 / 4)))) := by
        exact mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = _ := by rw [← sq_abs x.1]; ring
  have hswap := integral_integral_swap (μ := volume) (ν := μ) (f := fun r u => F (r,u)) hProd
  have hs₁ (r : ℝ) : (∫ u, F (r,u) ∂μ) =
      Real.pi * (H r * r * Real.tanh (Real.pi * r)) := by
    dsimp only [F, μ]
    rw [integral_const_mul, original_abel_halfLine_sine]
    ring
  have hs₂ (u : ℝ) : (∫ r, F (r,u)) =
      (∫ r : ℝ, H r * r * Real.sin (r * u)) / Real.sinh (u / 2) := by
    dsimp only [F]
    simp_rw [div_eq_mul_inv, ← mul_assoc, integral_mul_const]
  simp_rw [hs₁, hs₂, integral_const_mul] at hswap
  unfold radialKernel
  simp only [Real.cosh_zero]
  have heq : (∫ u : ℝ in Ioi 0, deriv f u / Real.sqrt (Real.cosh u - 1)) =
      (-(1 / (2 * Real.pi)) / Real.sqrt 2) * (∫ u, (∫ r : ℝ, H r * r * Real.sin (r * u)) /
        Real.sinh (u / 2) ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    rw [hder, original_abel_cosh_root u hu]
    generalize (∫ r : ℝ, H r * r * Real.sin (r * u)) = c
    ring
  rw [heq, ← hswap]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hsn : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hsn]
  rw [hs]
  ring

end WP.V5.Stage1.RegularizedHeat

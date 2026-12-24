import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelRadialDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Piecewise

/-! Convert the free resolvent equation and its diagonal flux into the
actual hyperbolic polar radial parameter and area density. -/

noncomputable section
set_option autoImplicit false

open Complex Filter Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private def radialSigma (r : ℝ) : ℝ := 2 * (Real.cosh r - 1)

private theorem radialSigma_pos {r : ℝ} (hr : 0 < r) : 0 < radialSigma r :=
  mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_cosh.mpr hr.ne'))

private theorem radialSigma_hasDerivAt (r : ℝ) :
    HasDerivAt radialSigma (2 * Real.sinh r) r :=
  ((Real.hasDerivAt_cosh r).sub_const 1).const_mul 2

private theorem radialSigma_density (r : ℝ) :
    radialSigma r * (radialSigma r + 4) / 2 = 2 * Real.sinh r ^ 2 := by
  unfold radialSigma
  nlinarith only [Real.cosh_sq_sub_sinh_sq r]

/-- The same explicit kernel evaluated at the actual hyperbolic
distance from its center. -/
def freeHyperbolicGreenProfile (z : ℂ) (r : ℝ) : ℂ :=
  freeHyperbolicResolventKernel z (radialSigma r)

private theorem green_profile_deriv (z : ℂ) (hz : 0 < z.re) (r : ℝ) (hr : 0 < r) :
    deriv (freeHyperbolicGreenProfile z) r =
      ((2 * Real.sinh r : ℝ) : ℂ) * deriv (freeHyperbolicResolventKernel z) (radialSigma r) := by
  have h := (free_hyperbolic_resolvent_radial_derivatives z hz (radialSigma r) (radialSigma_pos hr)).1
  have h' := h.scomp r (radialSigma_hasDerivAt r)
  have hD := h'.deriv
  rw [← h.deriv] at hD
  change deriv (fun q : ℝ => freeHyperbolicResolventKernel z (radialSigma q)) r = _
  simpa only [Function.comp_def,Complex.real_smul] using hD

private theorem green_profile_density (z : ℂ) (hz : 0 < z.re) (r : ℝ) (hr : 0 < r) :
    (Real.sinh r : ℂ) * deriv (freeHyperbolicGreenProfile z) r =
      ((radialSigma r * (radialSigma r + 4) / 2 : ℝ) : ℂ) *
        deriv (freeHyperbolicResolventKernel z) (radialSigma r) := by
  rw [green_profile_deriv z hz r hr,radialSigma_density]
  push_cast
  ring

/-- The free profile solves the actual radial divergence equation
with the hyperbolic density `sinh r`. -/
theorem free_hyperbolic_green_profile_divergence (z : ℂ) (hz : 0 < z.re)
    (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun q : ℝ => (Real.sinh q : ℂ) * deriv (freeHyperbolicGreenProfile z) q)
      ((Real.sinh r : ℂ) * (z * (z - 1)) * freeHyperbolicGreenProfile z r) r := by
  let t := radialSigma r
  have ht : 0 < t := radialSigma_pos hr
  let F (q : ℝ) := ((radialSigma q * (radialSigma q + 4) / 2 : ℝ) : ℂ)
  have hD := radialSigma_hasDerivAt r
  have hF : HasDerivAt F ((2 * Real.sinh r * (t + 2) : ℝ) : ℂ) r := by
    have hReal : HasDerivAt (fun q => radialSigma q * (radialSigma q + 4) / 2)
        (2 * Real.sinh r * (t + 2)) r := by
      convert ((hD.mul (hD.add_const 4)).div_const 2) using 1
      dsimp only [t]
      ring
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hReal
  have hK := (free_hyperbolic_resolvent_radial_derivatives z hz t ht).2
  have hK' : HasDerivAt
      (fun q => deriv (freeHyperbolicResolventKernel z) (radialSigma q))
      ((2 * Real.sinh r : ℝ) • deriv (deriv (freeHyperbolicResolventKernel z)) t) r := by
    have h := hK.scomp r hD
    simpa only [Function.comp_def,hK.deriv] using h
  have hProd := hF.mul hK'
  have hEq := free_hyperbolic_resolvent_kernel_radial_equation z hz t ht
  have hValue :
      F r * ((2 * Real.sinh r : ℝ) • deriv (deriv (freeHyperbolicResolventKernel z)) t) +
        ((2 * Real.sinh r * (t + 2) : ℝ) : ℂ) * deriv (freeHyperbolicResolventKernel z) t =
      (Real.sinh r : ℂ) * (z * (z - 1)) * freeHyperbolicGreenProfile z r := by
    have hEq' := sub_eq_zero.mp hEq
    calc
      _ =
        (Real.sinh r : ℂ) * (((t * (t + 4) : ℝ) : ℂ) *
            deriv (deriv (freeHyperbolicResolventKernel z)) t +
          ((2 * t + 4 : ℝ) : ℂ) * deriv (freeHyperbolicResolventKernel z) t) := by
        change (((t * (t + 4) / 2 : ℝ) : ℂ) *
          ((2 * Real.sinh r : ℝ) • deriv (deriv (freeHyperbolicResolventKernel z)) t)) + _ = _
        simp only [Complex.real_smul]
        push_cast
        ring
      _ = _ := by rw [hEq',← mul_assoc]; rfl
  have hProd' : HasDerivAt (fun q => F q * deriv (freeHyperbolicResolventKernel z) (radialSigma q))
      ((Real.sinh r : ℂ) * (z * (z - 1)) * freeHyperbolicGreenProfile z r) r := by
    have hValue' := (add_comm
      ((((2 * Real.sinh r * (t + 2) : ℝ) : ℂ) * deriv (freeHyperbolicResolventKernel z) t))
      (F r * ((2 * Real.sinh r : ℝ) • deriv (deriv (freeHyperbolicResolventKernel z)) t))).trans hValue
    rw [hValue'] at hProd
    exact hProd
  apply hProd'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with q hq
  exact green_profile_density z hz q hq

/-- The true circumference-weighted flux at the hyperbolic pole. -/
theorem free_hyperbolic_green_profile_flux (s : ℝ) (hs : 1 < s) :
    Tendsto (fun r : ℝ => (Real.sinh r : ℂ) * deriv (freeHyperbolicGreenProfile (s : ℂ)) r)
      (𝓝[>] (0 : ℝ)) (𝓝 (-((2 * Real.pi : ℝ) : ℂ)⁻¹)) := by
  have hz : 0 < ((s : ℝ) : ℂ).re := by simpa only [Complex.ofReal_re] using zero_lt_one.trans hs
  have hSigma : Tendsto radialSigma (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [radialSigma,Real.cosh_zero,sub_self,mul_zero] using
        ((radialSigma_hasDerivAt 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact radialSigma_pos hr
  have hFlux := (free_hyperbolic_resolvent_diagonal_flux s hs).comp hSigma
  have hFactor : Tendsto (fun r : ℝ => (((radialSigma r + 4) / 2 : ℝ) : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 : ℂ)) := by
    have hRS : Continuous radialSigma :=
      continuous_iff_continuousAt.mpr (fun q => (radialSigma_hasDerivAt q).continuousAt)
    have hC : Continuous (fun q : ℝ => (((radialSigma q + 4) / 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hRS.add continuous_const).div_const 2)
    simpa only [radialSigma,Real.cosh_zero,sub_self,mul_zero,zero_add,show (4 : ℝ) / 2 = 2 by norm_num,
      Complex.ofReal_ofNat] using (hC.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hValue : (2 : ℂ) * (-((4 * Real.pi : ℝ) : ℂ)⁻¹) =
      -((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  have h := hFactor.mul hFlux
  rw [hValue] at h
  apply h.congr' _
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [green_profile_density (s : ℂ) hz r hr]
  change (((radialSigma r + 4) / 2 : ℝ) : ℂ) *
    ((radialSigma r : ℂ) * deriv (freeHyperbolicResolventKernel (s : ℂ)) (radialSigma r)) = _
  push_cast
  ring

end WP.V5.Spectral.SchulzeExact

namespace WP.V5.Spectral.SchulzeExact

open MeasureTheory

/-- Green's identity for a compact hyperbolic radial test, with its
physical weight and the established diagonal flux. Its forcing can
be the angular average of the actual positive Laplacian. -/
theorem free_hyperbolic_radial_green_identity (s : ℝ) (hs : 1 < s) (φ Lφ : ℝ → ℂ)
    (hφ : ContDiff ℝ 2 φ) (hSupp : HasCompactSupport φ)
    (hForcing : ∀ r > (0 : ℝ),
      HasDerivAt (fun r : ℝ => (Real.sinh r : ℂ) * deriv φ r)
        (-((Real.sinh r : ℂ) * Lφ r)) r)
    (hNear : Tendsto (fun r : ℝ => (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hInt : IntegrableOn (fun r : ℝ => (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r *
      (Lφ r + ((s : ℂ) * ((s : ℂ) - 1)) * φ r)) (Ioi 0)) :
    (∫ r in Ioi (0 : ℝ), (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r *
      (Lφ r + ((s : ℂ) * ((s : ℂ) - 1)) * φ r)) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) * φ 0 := by
  let G := freeHyperbolicGreenProfile (s : ℂ)
  let c := (s : ℂ) * ((s : ℂ) - 1)
  let v (r : ℝ) : ℂ := (Real.sinh r : ℂ) * G r * (Lφ r + c * φ r)
  let W (r : ℝ) : ℂ :=
    ((Real.sinh r : ℂ) * deriv G r) * φ r - G r * ((Real.sinh r : ℂ) * deriv φ r)
  let Λ := -((2 * Real.pi : ℝ) : ℂ)⁻¹ * φ 0
  let W₀ := Function.update W 0 Λ
  have hsRe : 0 < ((s : ℝ) : ℂ).re := zero_lt_one.trans hs
  have hφD := hφ.differentiable (by norm_num)
  have hφDeriv : Continuous (deriv φ) := (hφ.continuous_deriv (by norm_num))
  have hWDeriv (r : ℝ) (hr : 0 < r) : HasDerivAt W (v r) r := by
    have hD := (free_hyperbolic_resolvent_radial_derivatives (s : ℂ) hsRe
      (radialSigma r) (radialSigma_pos hr)).1
    have hGDiff : DifferentiableAt ℝ G r :=
      hD.differentiableAt.comp r (radialSigma_hasDerivAt r).differentiableAt
    have h := ((free_hyperbolic_green_profile_divergence (s : ℂ) hsRe r hr).mul
      (hφD r).hasDerivAt).sub (hGDiff.hasDerivAt.mul (hForcing r hr))
    convert h using 1
    dsimp only [v,c,G]
    ring
  have hW₀Deriv (r : ℝ) (hr : 0 < r) : HasDerivAt W₀ (v r) r := by
    apply (hWDeriv r hr).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact Function.update_of_ne hx.ne' _ _
  have hGone : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 Λ) := by
    have hLeft := (free_hyperbolic_green_profile_flux s hs).mul
      (hφ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hRight := hNear.mul (hφDeriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hR : Tendsto (fun r => G r * ((Real.sinh r : ℂ) * deriv φ r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hEq (r : ℝ) : G r * ((Real.sinh r : ℂ) * deriv φ r) =
          (Real.sinh r : ℂ) * G r * deriv φ r := by ring
      simpa only [hEq,zero_mul] using hRight
    simpa only [W,Λ,sub_zero] using hLeft.sub hR
  have hC : ContinuousWithinAt W₀ (Ici (0 : ℝ)) (0 : ℝ) := by
    apply continuousWithinAt_update_same.mpr
    have hSet : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext x
      constructor
      · exact fun hx => lt_of_le_of_ne hx.1 (Ne.symm hx.2)
      · intro hx
        have hxPos : 0 < x := mem_Ioi.mp hx
        exact ⟨mem_Ici.mpr hxPos.le, by simpa only [mem_singleton_iff] using hxPos.ne'⟩
    rw [hSet]
    exact hGone
  have hGoneInf : Tendsto W₀ atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := hSupp.isCompact.bddAbove
    have hEq : W₀ =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop (max R 0)] with x hx
      have hx₀ : 0 < x := (le_max_right _ _).trans_lt hx
      have hxR : R < x := (le_max_left _ _).trans_lt hx
      have hX : x ∉ tsupport φ := fun h => hxR.not_ge (hR h)
      change Function.update W 0 Λ x = _
      rw [Function.update_of_ne hx₀.ne']
      have hPhi : φ x = 0 := image_eq_zero_of_notMem_tsupport hX
      have hD : deriv φ x = 0 := deriv_of_notMem_tsupport hX
      simp only [W, hPhi, hD, mul_zero, sub_zero, Pi.zero_apply]
    exact tendsto_const_nhds.congr' hEq.symm
  change (∫ r in Ioi (0 : ℝ), v r) = _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hC hW₀Deriv hInt hGoneInf]
  change 0 - Function.update W 0 Λ 0 = _
  rw [Function.update_self, zero_sub]
  simp only [Λ, neg_mul, neg_neg]

end WP.V5.Spectral.SchulzeExact

namespace WP.V5.Spectral.SchulzeExact

open MeasureTheory

/-- The Green profile times the genuine polar area density tends to
zero at its pole. -/
theorem free_hyperbolic_green_density_zero (s : ℝ) (hs : 1 < s) :
    Tendsto (fun r : ℝ => (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := free_hyperbolic_resolvent_kernel_near_diagonal_bound s hs
  have hSigma : Tendsto radialSigma (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [radialSigma, Real.cosh_zero, sub_self, mul_zero] using
      ((radialSigma_hasDerivAt 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hLimit : Tendsto (fun r : ℝ => 2 * C * (radialSigma r) ^ (1/4 : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hQ := (Real.continuousAt_rpow_const 0 (1/4 : ℝ) (Or.inr (by norm_num))).tendsto
    have hZ : (0 : ℝ) ^ (1/4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [hZ] at hQ
    simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds (x := 2 * C)).mul (hQ.comp hSigma)
  refine squeeze_zero_norm' ?_ hLimit
  filter_upwards [self_mem_nhdsWithin, hSigma.eventually (Iio_mem_nhds zero_lt_one)] with r hr hSmall
  let t := radialSigma r
  have ht : 0 < t := radialSigma_pos hr
  have htle : t ≤ 1 := le_of_lt (mem_Iio.mp hSmall)
  have hSinh : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.mpr (mem_Ioi.mp hr).le
  have hqBound : Real.sinh r ≤ 2 * Real.sqrt t := by
    apply (sq_le_sq₀ hSinh (by positivity)).mp
    have hd := radialSigma_density r
    change t * (t + 4) / 2 = 2 * (Real.sinh r) ^ 2 at hd
    have hd' := mul_le_mul_of_nonneg_left (show t + 4 ≤ 5 by linarith) ht.le
    nlinarith only [hd, hd', Real.sq_sqrt ht.le, ht]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSinh]
  calc
    _ ≤ (2 * Real.sqrt t) * (C * t ^ (-(1/4 : ℝ))) :=
      mul_le_mul hqBound (hB t ht) (norm_nonneg _) (by positivity)
    _ = 2 * C * t ^ (1/4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have hPow : t ^ (1 / (2 : ℝ)) * t ^ (-(1/4 : ℝ)) = t ^ (1/4 : ℝ) := by
        rw [← Real.rpow_add ht]
        norm_num
      calc
        _ = 2 * C * (t ^ (1 / (2 : ℝ)) * t ^ (-(1/4 : ℝ))) := by ring
        _ = _ := by rw [hPow]

end WP.V5.Spectral.SchulzeExact

namespace WP.V5.Spectral.SchulzeExact

open MeasureTheory

/-- The normalized Green profile inverts the shifted radial
hyperbolic Laplacian on compact smooth radial tests. -/
theorem free_hyperbolic_radial_green_compact_test (s : ℝ) (hs : 1 < s) (φ Lφ : ℝ → ℂ)
    (hφ : ContDiff ℝ 2 φ) (hSupp : HasCompactSupport φ) (hL : ContinuousOn Lφ (Ici 0))
    (hForcing : ∀ r > (0 : ℝ),
      HasDerivAt (fun r : ℝ => (Real.sinh r : ℂ) * deriv φ r)
        (-((Real.sinh r : ℂ) * Lφ r)) r) :
    (∫ r in Ioi (0 : ℝ), (Real.sinh r : ℂ) * freeHyperbolicGreenProfile (s : ℂ) r *
      (Lφ r + ((s : ℂ) * ((s : ℂ) - 1)) * φ r)) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) * φ 0 := by
  let G := freeHyperbolicGreenProfile (s : ℂ)
  let c := (s : ℂ) * ((s : ℂ) - 1)
  let Ψ (r : ℝ) : ℂ := (Real.sinh r : ℂ) * G r
  let F (r : ℝ) : ℂ := Ψ r * (Lφ r + c * φ r)
  have hNear := free_hyperbolic_green_density_zero s hs
  have hΨ : ContinuousOn Ψ (Ici (0 : ℝ)) := by
    intro r hr
    rcases hr.out.eq_or_lt with he | hp
    · subst r
      have hZero : Ψ 0 = 0 := by simp [Ψ]
      apply continuousWithinAt_Ioi_iff_Ici.mp
      change Tendsto Ψ (𝓝[>] (0 : ℝ)) (𝓝 (Ψ 0))
      rw [hZero]
      exact hNear
    · have hsRe : 0 < ((s : ℝ) : ℂ).re := zero_lt_one.trans hs
      have hD := (free_hyperbolic_resolvent_radial_derivatives (s : ℂ) hsRe
        (radialSigma r) (radialSigma_pos hp)).1
      have hGC : ContinuousAt G r :=
        hD.continuousAt.comp (radialSigma_hasDerivAt r).continuousAt
      exact ((Complex.continuous_ofReal.comp Real.continuous_sinh).continuousAt.mul hGC).continuousWithinAt
  have hCont : ContinuousOn F (Ici (0 : ℝ)) :=
    hΨ.mul (hL.add (continuousOn_const.mul hφ.continuous.continuousOn))
  obtain ⟨R, hR⟩ := hSupp.isCompact.bddAbove
  let B := max R 0
  have hIcc : IntegrableOn F (Icc 0 B) := (hCont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hIoi : IntegrableOn F (Ioi B) := by
    apply integrableOn_zero.congr_fun _ measurableSet_Ioi
    intro r hr
    have hrB : B < r := mem_Ioi.mp hr
    have hp : 0 < r := (le_max_right R 0).trans_lt hrB
    have hNot (q : ℝ) (hq : B < q) : q ∉ tsupport φ :=
      fun h => ((le_max_left R 0).trans_lt hq).not_ge (hR h)
    have hφZero : φ r = 0 := image_eq_zero_of_notMem_tsupport (hNot r hrB)
    have hD : HasDerivAt (fun q : ℝ => (Real.sinh q : ℂ) * deriv φ q) 0 r := by
      apply (hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hrB] with q hq
      rw [deriv_of_notMem_tsupport (hNot q hq), mul_zero]
    have hLZero : Lφ r = 0 := by
      have hS : (Real.sinh r : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hp).ne'
      have hE := (hForcing r hp).unique hD
      exact (mul_eq_zero.mp (neg_eq_zero.mp hE)).resolve_left hS
    simp only [F,hφZero,hLZero,mul_zero,add_zero]
  have hInt : IntegrableOn F (Ioi 0) := by
    apply (hIcc.union hIoi).mono_set
    intro r hr
    by_cases hr' : r ≤ B
    · exact Or.inl ⟨(mem_Ioi.mp hr).le,hr'⟩
    · exact Or.inr (mem_Ioi.mpr (lt_of_not_ge hr'))
  exact free_hyperbolic_radial_green_identity s hs φ Lφ hφ hSupp hForcing hNear hInt

end WP.V5.Spectral.SchulzeExact

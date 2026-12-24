import Math.Analysis.WeakElliptic.LocalizedSobolevEquation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace WP.Analysis.WeakElliptic

private def d (v : ℂ) (f : ℂ → ℂ) (x : ℂ) : ℂ := fderiv ℝ f x v

private theorem d_smooth (v : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (d v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem d_two (v : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (x : ℂ) :
    d v (d v f) x = iteratedFDeriv ℝ 2 f x ![v, v] := by
  let A : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ v
  have h := A.hasFDerivAt.comp x
    (((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) x).hasFDerivAt)
  change fderiv ℝ (A ∘ fderiv ℝ f) x v = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, iteratedFDeriv_two_apply]
  rfl

private theorem integral_first_direction_swap {φ u : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hu : ContDiff ℝ ∞ u) (v : ℂ) :
    (∫ z, φ z * d v u z) = -(∫ z, d v φ z * u z) := by
  have hi₁ : Integrable (fun z => d v φ z * u z) :=
    ((d_smooth v hφ).continuous.mul hu.continuous).integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ v).mul_right
  have hi₂ : Integrable (fun z => φ z * d v u z) :=
    (hφ.continuous.mul (d_smooth v hu).continuous).integrable_of_hasCompactSupport hφc.mul_right
  have hi₃ : Integrable (fun z => φ z * u z) :=
    (hφ.continuous.mul hu.continuous).integrable_of_hasCompactSupport hφc.mul_right
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v) hi₁ hi₂ hi₃
    (fun z _ => hφ.differentiable (by simp) z) (fun z _ => hu.differentiable (by simp) z)

/-- The Euclidean Laplacian transposes against every compact smooth test. -/
theorem integral_laplacian_test_swap {φ u : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hu : ContDiff ℝ ∞ u) :
    (∫ z, Δ φ z * u z) = ∫ z, φ z * Δ u z := by
  have swap (v : ℂ) : (∫ z, d v (d v φ) z * u z) = ∫ z, φ z * d v (d v u) z := by
    have h₁ := integral_first_direction_swap hφ hφc (d_smooth v hu) v
    have h₂ := integral_first_direction_swap (d_smooth v hφ) (hφc.fderiv_apply ℝ v) hu v
    rw [h₁, h₂, neg_neg]
  have hLeft (v : ℂ) : Integrable (fun z => d v (d v φ) z * u z) :=
    ((d_smooth v (d_smooth v hφ)).continuous.mul hu.continuous).integrable_of_hasCompactSupport
      ((hφc.fderiv_apply ℝ v).fderiv_apply ℝ v).mul_right
  have hRight (v : ℂ) : Integrable (fun z => φ z * d v (d v u) z) :=
    (hφ.continuous.mul (d_smooth v (d_smooth v hu)).continuous).integrable_of_hasCompactSupport hφc.mul_right
  simp_rw [laplacian_eq_iteratedFDeriv_complexPlane, ← d_two 1 hφ, ← d_two Complex.I hφ,
    ← d_two 1 hu, ← d_two Complex.I hu, add_mul, mul_add]
  rw [integral_add (hLeft 1) (hLeft Complex.I), integral_add (hRight 1) (hRight Complex.I),
    swap 1, swap Complex.I]

/-- A smooth local representative of a weak solution satisfies the same
Euclidean equation pointwise in the original open set. -/
theorem smooth_satisfies_forced_weak_equation {U : Set ℂ} {V F f u : ℂ → ℂ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U) (hF : ContDiffOn ℝ ∞ F U) (hu : ContDiff ℝ ∞ u)
    (hAe : u =ᵐ[volume.restrict U] f)
    (hTest : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Δ φ z * f z) = (∫ z, φ z * V z * f z) + ∫ z, φ z * F z) :
    EqOn (Δ u) (V * u + F) U := by
  let residual := Δ u - (V * u + F)
  have hLc : Continuous (Δ u) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp_rw [← d_two 1 hu, ← d_two Complex.I hu]
    exact (d_smooth 1 (d_smooth 1 hu)).continuous.add
      (d_smooth Complex.I (d_smooth Complex.I hu)).continuous
  have hCont : ContinuousOn residual U :=
    hLc.continuousOn.sub ((hV.continuousOn.mul hu.continuous.continuousOn).add hF.continuousOn)
  have hLocal : LocallyIntegrableOn residual U volume := hCont.locallyIntegrableOn hU.measurableSet
  have hAE : ∀ᵐ z ∂volume, z ∈ U → u z = f z :=
    (ae_restrict_iff' hU.measurableSet).mp hAe
  have hResid : ∀ᵐ z ∂volume, z ∈ U → residual z = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal
    intro φ hφ hφc hφU
    let ψ (z : ℂ) : ℂ := (φ z : ℂ)
    have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hφ
    have hψc : HasCompactSupport ψ := hφc.comp_left Complex.ofReal_zero
    have hψU : tsupport ψ ⊆ U := by
      apply (closure_mono ?_).trans hφU
      intro z hz hφz
      exact hz (by simp [ψ, hφz])
    have hZeroψ (z : ℂ) (hz : z ∉ U) : ψ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (hψU h))
    have hZeroΔψ (z : ℂ) (hz : z ∉ U) : Δ ψ z = 0 := by
      have hz' := fun h => hz (hψU h)
      have hN : ψ =ᶠ[𝓝 z] (0 : ℂ → ℂ) := by
        filter_upwards [(isClosed_tsupport (f := ψ)).isOpen_compl.mem_nhds hz'] with w hw
        exact image_eq_zero_of_notMem_tsupport hw
      rw [(laplacian_congr_nhds hN).eq_of_nhds]
      change Δ (fun _ : ℂ => (0 : ℂ)) z = 0
      rw [laplacian_const]
      rfl
    have hWeak : (∫ z, Δ ψ z * u z) = (∫ z, ψ z * V z * u z) + ∫ z, ψ z * F z := by
      calc
        _ = ∫ z, Δ ψ z * f z := by
          apply integral_congr_ae
          filter_upwards [hAE] with z hz
          by_cases h : z ∈ U
          · rw [hz h]
          · simp [hZeroΔψ z h]
        _ = (∫ z, ψ z * V z * f z) + ∫ z, ψ z * F z := hTest ψ hψ hψc hψU
        _ = _ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hAE] with z hz
          by_cases h : z ∈ U
          · rw [hz h]
          · simp [hZeroψ z h]
    have hi₁ : Integrable (fun z => ψ z * Δ u z) :=
      (hψ.continuous.mul hLc).integrable_of_hasCompactSupport hψc.mul_right
    have hContinuousProduct := (cutoff_potential_smooth hU hV hψ hψU).continuous.mul hu.continuous
    have hi₂ : Integrable (fun z => ψ z * V z * u z) :=
      hContinuousProduct.integrable_of_hasCompactSupport hψc.mul_right.mul_right
    have hi₃ : Integrable (fun z => ψ z * F z) :=
      (cutoff_potential_smooth hU hF hψ hψU).continuous.integrable_of_hasCompactSupport
        hψc.mul_right
    have hPoint : (fun z => φ z • residual z) =
        (fun z => ψ z * Δ u z - (ψ z * V z * u z + ψ z * F z)) := by
      funext z
      rw [Complex.real_smul]
      dsimp only [ψ, residual, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      ring
    have hiSum : Integrable (fun z => ψ z * V z * u z + ψ z * F z) := hi₂.add hi₃
    rw [hPoint, integral_sub hi₁ hiSum, integral_add hi₂ hi₃,
      ← integral_laplacian_test_swap hψ hψc hu, hWeak, sub_self]
  have hResid' : residual =ᵐ[volume.restrict U] (0 : ℂ → ℂ) :=
    (ae_restrict_iff' hU.measurableSet).mpr hResid
  intro z hz
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hResid' hU hCont continuous_const.continuousOn hz)

/-- A smooth local representative of a weak solution satisfies the same
Euclidean equation pointwise in the original open set. -/
theorem smooth_satisfies_weak_equation {U : Set ℂ} {V f u : ℂ → ℂ}
    (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U) (hu : ContDiff ℝ ∞ u)
    (hAe : u =ᵐ[volume.restrict U] f)
    (hTest : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ z, Δ φ z * f z) = ∫ z, φ z * V z * f z) :
    EqOn (Δ u) (V * u) U := by
  simpa using smooth_satisfies_forced_weak_equation hU hV (F := 0) contDiffOn_const hu hAe
    (fun φ hφ hφc hφU => by simpa using hTest φ hφ hφc hφU)

end WP.Analysis.WeakElliptic

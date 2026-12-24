import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compactly supported smooth radial compression with the exact linear
scaling on a prescribed smaller disk. -/

noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

private def compressionWeight (inner outer scale t s : ℝ) : ℝ :=
  1 - (1 - scale) * Real.smoothTransition t *
    (1 - Real.smoothTransition ((s - inner ^ 2) / (outer ^ 2 - inner ^ 2)))

private theorem compressionWeight_core {inner outer scale t s : ℝ}
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hs : s ≤ inner ^ 2) :
    compressionWeight inner outer scale t s = 1 - (1 - scale) * Real.smoothTransition t := by
  rw [compressionWeight, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hWidth.le)]
  ring

private theorem compressionWeight_outer {inner outer scale t s : ℝ}
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hs : outer ^ 2 ≤ s) :
    compressionWeight inner outer scale t s = 1 := by
  rw [compressionWeight, Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ hWidth).2 (by linarith))]
  ring

private theorem compressionWeight_bounds {inner outer scale : ℝ}
    (hScale : 0 < scale) (hScaleLe : scale ≤ 1) (t s : ℝ) :
    0 < compressionWeight inner outer scale t s ∧
      compressionWeight inner outer scale t s ≤ 1 := by
  let a := Real.smoothTransition t
  let b := 1 - Real.smoothTransition ((s - inner ^ 2) / (outer ^ 2 - inner ^ 2))
  have ha0 : 0 ≤ a := Real.smoothTransition.nonneg _
  have ha1 : a ≤ 1 := Real.smoothTransition.le_one _
  have hb0 : 0 ≤ b := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hb1 : b ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hNonneg := mul_nonneg (mul_nonneg (sub_nonneg.mpr hScaleLe) ha0) hb0
  have hBound : (1 - scale) * a * b ≤ 1 - scale :=
    (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hScaleLe) ha0) hb1).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr hScaleLe) ha1)
  change 0 < 1 - (1 - scale) * a * b ∧ 1 - (1 - scale) * a * b ≤ 1
  exact ⟨by linarith, by linarith⟩

private theorem compressionWeight_smooth (inner outer scale : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => compressionWeight inner outer scale p.1 p.2) := by
  unfold compressionWeight
  fun_prop

private theorem compressionWeight_mono {inner outer scale : ℝ}
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hScaleLe : scale ≤ 1) (t : ℝ) :
    Monotone (compressionWeight inner outer scale t) := by
  intro x y hxy
  have h := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy (inner ^ 2)) hWidth.le)
  rw [compressionWeight, compressionWeight]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_left h _)
    (mul_nonneg (sub_nonneg.mpr hScaleLe) (Real.smoothTransition.nonneg _))) _

private def compressionRadius (inner outer scale t x : ℝ) : ℝ :=
  x * compressionWeight inner outer scale t (x ^ 2)

private theorem compressionRadius_smooth (inner outer scale t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (compressionRadius inner outer scale t) := by
  have h := (compressionWeight_smooth inner outer scale).comp
    (contDiff_const.prodMk (contDiff_id.pow 2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (t, x ^ 2)))
  exact contDiff_id.mul h

private theorem compressionRadius_deriv_pos {inner outer scale : ℝ}
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (t x : ℝ) : 0 < deriv (compressionRadius inner outer scale t) x := by
  let w := compressionWeight inner outer scale t
  have hW : ContDiff ℝ (⊤ : ℕ∞) w :=
    (compressionWeight_smooth inner outer scale).comp
      (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (t, s)))
  have hDerivative := (hW.differentiable (by simp) (x ^ 2)).hasDerivAt
  have hSquare : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x)
  have hChain : HasDerivAt (fun y : ℝ => w (y ^ 2)) (deriv w (x ^ 2) * (2 * x)) x :=
    hDerivative.comp (h := fun y : ℝ => y ^ 2) x hSquare
  have hProd := (hasDerivAt_id x).mul hChain
  change 0 < deriv (id * fun y => w (y ^ 2)) x
  rw [hProd.deriv]
  change 0 < 1 * w (x ^ 2) + x * (deriv w (x ^ 2) * (2 * x))
  have hPositive : 0 < w (x ^ 2) := (compressionWeight_bounds hScale hScaleLe t (x ^ 2)).1
  have hNonnegative := (compressionWeight_mono hWidth hScaleLe t).deriv_nonneg (x := x ^ 2)
  rw [one_mul, show x * (deriv w (x ^ 2) * (2 * x)) = 2 * (x ^ 2) * deriv w (x ^ 2) by ring]
  exact add_pos_of_pos_of_nonneg hPositive
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg x)) hNonnegative)

private theorem compressionRadius_outer {inner outer scale t x : ℝ}
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hOuter : 0 ≤ outer) (hx : outer ≤ |x|) :
    compressionRadius inner outer scale t x = x := by
  have hn : outer ^ 2 ≤ x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hOuter hx 2
  rw [compressionRadius, compressionWeight_outer hWidth hn, mul_one]

private theorem compressionRadius_surjective {inner outer scale t : ℝ}
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hOuterNonneg : 0 ≤ outer) :
    Function.Surjective (compressionRadius inner outer scale t) := by
  intro y
  let R := max (|y| + 1) (outer + 1)
  have hR : 0 ≤ R := (add_nonneg (abs_nonneg _) (by norm_num)).trans (le_max_left _ _)
  have hOuter : outer ≤ R := (le_add_of_nonneg_right (by norm_num)).trans (le_max_right _ _)
  have hy : |y| ≤ R := (le_add_of_nonneg_right (by norm_num)).trans (le_max_left _ _)
  have hL : compressionRadius inner outer scale t (-R) = -R :=
    compressionRadius_outer hWidth hOuterNonneg (by simpa [abs_of_nonneg hR] using hOuter)
  have hU : compressionRadius inner outer scale t R = R :=
    compressionRadius_outer hWidth hOuterNonneg (by simpa [abs_of_nonneg hR] using hOuter)
  apply intermediate_value_univ (-R) R (compressionRadius_smooth _ _ _ _).continuous
  simpa only [hL, hU, mem_Icc] using abs_le.mp hy

private def compressionRadiusOrderIso {inner outer scale : ℝ}
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hOuter : 0 ≤ outer)
    (hScale : 0 < scale) (hScaleLe : scale ≤ 1) (t : ℝ) : ℝ ≃o ℝ :=
  (strictMono_of_deriv_pos (compressionRadius_deriv_pos hWidth hScale hScaleLe t))
    |>.orderIsoOfSurjective _ (compressionRadius_surjective hWidth hOuter)

private theorem compressionRadiusOrderIso_inverse_smooth {inner outer scale : ℝ}
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hOuter : 0 ≤ outer)
    (hScale : 0 < scale) (hScaleLe : scale ≤ 1) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) ((compressionRadiusOrderIso hWidth hOuter hScale hScaleLe t).symm : ℝ → ℝ) := by
  let e := (compressionRadiusOrderIso hWidth hOuter hScale hScaleLe t).toHomeomorph
  change ContDiff ℝ (⊤ : ℕ∞) (e.symm : ℝ → ℝ)
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (e : ℝ → ℝ) := compressionRadius_smooth _ _ _ _
  exact e.contDiff_symm_deriv
    (fun x => (compressionRadius_deriv_pos hWidth hScale hScaleLe t x).ne')
    (fun x => (hSmooth.differentiable (by simp) x).hasDerivAt) hSmooth

private def radialCompression (inner outer scale t : ℝ) (z : ℂ) : ℂ :=
  compressionWeight inner outer scale t (‖z‖ ^ 2) • z

private theorem radialCompression_smooth (inner outer scale : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => radialCompression inner outer scale p.1 p.2) :=
  ((compressionWeight_smooth inner outer scale).comp
    (contDiff_fst.prodMk (contDiff_snd.norm_sq ℂ))).smul contDiff_snd

private theorem radialCompression_core {inner outer scale t : ℝ} (z : ℂ)
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hz : ‖z‖ ≤ inner) :
    radialCompression inner outer scale t z = (1 - (1 - scale) * Real.smoothTransition t) • z := by
  rw [radialCompression, compressionWeight_core hWidth
    (pow_le_pow_left₀ (norm_nonneg _) hz 2)]

private theorem radialCompression_outer {inner outer scale t : ℝ} (z : ℂ)
    (hWidth : 0 < outer ^ 2 - inner ^ 2) (hOuter : 0 ≤ outer) (hz : outer ≤ ‖z‖) :
    radialCompression inner outer scale t z = z := by
  rw [radialCompression, compressionWeight_outer hWidth
    (pow_le_pow_left₀ hOuter hz 2), one_smul]

private theorem radialCompression_zero (inner outer scale : ℝ) (z : ℂ) :
    radialCompression inner outer scale 0 z = z := by
  simp [radialCompression, compressionWeight]

private theorem radialCompression_norm {inner outer scale t : ℝ} (z : ℂ)
    (hScale : 0 < scale) (hScaleLe : scale ≤ 1) :
    ‖radialCompression inner outer scale t z‖ = compressionRadius inner outer scale t ‖z‖ := by
  rw [radialCompression, norm_smul, Real.norm_eq_abs, abs_of_pos
    (compressionWeight_bounds hScale hScaleLe t (‖z‖ ^ 2)).1, compressionRadius, mul_comm]

/-- Radial compression on a complex disk through smooth ambient homeomorphisms.
The coefficients are real and positive so the argument of a nonzero point is fixed. -/
theorem exists_smooth_radial_compression
    {inner outer scale : ℝ} (hInner : 0 < inner) (hRadii : inner < outer)
    (hScale : 0 < scale) (hScaleLe : scale ≤ 1) :
    ∃ F : ℝ → ℂ ≃ₜ ℂ,
      F 0 = Homeomorph.refl _ ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ => F p.1 p.2) ∧
      (∀ t, ContDiff ℝ (⊤ : ℕ∞) ((F t).symm : ℂ → ℂ)) ∧
      (∀ t z, outer ≤ ‖z‖ → F t z = z) ∧
      (∀ t z, ‖F t z‖ ≤ ‖z‖) ∧
      ∀ t z, ‖z‖ ≤ inner → F t z =
        (1 - (1 - scale) * Real.smoothTransition t) • z := by
  have hWidth : 0 < outer ^ 2 - inner ^ 2 :=
    sub_pos.2 (pow_lt_pow_left₀ hRadii hInner.le (by norm_num))
  have hOuter : 0 ≤ outer := (hInner.trans hRadii).le
  let e (t : ℝ) := compressionRadiusOrderIso hWidth hOuter hScale hScaleLe t
  let w (t : ℝ) := compressionWeight inner outer scale t
  let f := radialCompression inner outer scale
  let g (t : ℝ) (z : ℂ) := (w t ((e t).symm ‖z‖ ^ 2))⁻¹ • z
  have hW (t s : ℝ) : 0 < w t s := (compressionWeight_bounds hScale hScaleLe t s).1
  have hWSmooth (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (w t) :=
    (compressionWeight_smooth inner outer scale).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (t, s)))
  have heZero (t : ℝ) : e t 0 = 0 := by
    change compressionRadius inner outer scale t 0 = 0
    simp [compressionRadius]
  have hInvZero (t : ℝ) : (e t).symm 0 = 0 := by
    exact (e t).symm_apply_eq.mpr (heZero t).symm
  have hNorm (t : ℝ) (z : ℂ) : ‖f t z‖ = e t ‖z‖ :=
    radialCompression_norm z hScale hScaleLe
  have hLeft (t : ℝ) : Function.LeftInverse (g t) (f t) := by
    intro z
    change (w t ((e t).symm ‖f t z‖ ^ 2))⁻¹ •
      (w t (‖z‖ ^ 2) • z) = z
    rw [hNorm, OrderIso.symm_apply_apply, smul_smul, inv_mul_cancel₀ (hW _ _).ne', one_smul]
  have hRight (t : ℝ) : Function.RightInverse (g t) (f t) := by
    intro z
    let r := (e t).symm ‖z‖
    have heq : r * w t (r ^ 2) = ‖z‖ := (e t).apply_symm_apply _
    have hNormG : ‖g t z‖ = r := by
      change ‖(w t (r ^ 2))⁻¹ • z‖ = r
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hW _ _), ← heq,
        mul_left_comm, inv_mul_cancel₀ (hW _ _).ne', mul_one]
    change w t (‖g t z‖ ^ 2) • ((w t (r ^ 2))⁻¹ • z) = z
    rw [hNormG, smul_smul, mul_inv_cancel₀ (hW _ _).ne', one_smul]
  have hg (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (g t) := by
    let h (z : ℂ) := (e t).symm ‖z‖
    have hh : ContDiff ℝ (⊤ : ℕ∞) ((e t).symm : ℝ → ℝ) :=
      compressionRadiusOrderIso_inverse_smooth hWidth hOuter hScale hScaleLe t
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      have hAt : ContinuousAt h 0 := hh.continuous.continuousAt.comp continuous_norm.continuousAt
      have hNear : ∀ᶠ y in 𝓝 (0 : ℂ), |h y| < inner := by
        have h0 : h 0 = 0 := by simpa [h] using hInvZero t
        exact (hAt.abs.tendsto) (Iio_mem_nhds (by simpa only [h0, abs_zero] using hInner))
      have hEq : g t =ᶠ[𝓝 (0 : ℂ)]
          (fun y => (1 - (1 - scale) * Real.smoothTransition t)⁻¹ • y) := by
        filter_upwards [hNear] with y hy
        have hy' : h y ^ 2 ≤ inner ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (h y)) hy.le 2
        change (compressionWeight inner outer scale t (h y ^ 2))⁻¹ • y = _
        rw [compressionWeight_core hWidth hy']
      have hSmooth : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun y : ℂ => (1 - (1 - scale) * Real.smoothTransition t)⁻¹ • y) 0 :=
        contDiffAt_id.const_smul _
      exact hSmooth.congr_of_eventuallyEq hEq
    · have hn : ContDiffAt ℝ (⊤ : ℕ∞) (norm : ℂ → ℝ) z := contDiffAt_norm ℂ hz
      have hLocal : ContDiffAt ℝ (⊤ : ℕ∞) h z := hh.contDiffAt.comp z hn
      have hWeight : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => w t (h y ^ 2)) z :=
        (hWSmooth t).contDiffAt.comp z (hLocal.pow 2)
      exact (hWeight.inv (hW _ _).ne').smul contDiffAt_id
  let F (t : ℝ) : ℂ ≃ₜ ℂ := {
    toFun := f t
    invFun := g t
    left_inv := hLeft t
    right_inv := hRight t
    continuous_toFun := ((radialCompression_smooth inner outer scale).comp
      (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (t, z)))).continuous
    continuous_invFun := (hg t).continuous }
  refine ⟨F, Homeomorph.ext (radialCompression_zero inner outer scale),
    radialCompression_smooth inner outer scale, hg, ?_, ?_, ?_⟩
  · exact fun t z => radialCompression_outer z hWidth (hInner.trans hRadii).le
  · intro t z
    rw [show ‖F t z‖ = e t ‖z‖ from hNorm t z]
    exact mul_le_of_le_one_right (norm_nonneg z)
      (compressionWeight_bounds hScale hScaleLe t (‖z‖ ^ 2)).2
  · exact fun t z => radialCompression_core z hWidth


end WP.Spectral.RelativeGeodesic

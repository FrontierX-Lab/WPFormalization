import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! The measured cross-cut square estimate for the native opposite-side
Green majorant, with the exact radial integrals. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter

namespace WP.V5.Spectral.SchulzeExact

/-- An opposite-side Green envelope on the physical area ray controls
the full square integral, including both original probability angles. -/
theorem cylinder_cross_cut_square_bound {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μX : Measure X) (μY : Measure Y)
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (r A B C : ℝ) (hr : 1 / 2 < r) (hA : 0 < A) (hB : 0 < B)
    (K : (ℝ × X) × (ℝ × Y) → ℂ)
    (hK : let ν := ((volume.restrict (Ioi A)).prod μX).prod ((volume.restrict (Ioi B)).prod μY)
          AEStronglyMeasurable K ν)
    (hBound : let ν := ((volume.restrict (Ioi A)).prod μX).prod ((volume.restrict (Ioi B)).prod μY)
              ∀ᵐ p ∂ν, ‖K p‖ ≤ C * p.1.1 ^ (-r) * p.2.1 ^ (-r)) :
    let ν := ((volume.restrict (Ioi A)).prod μX).prod ((volume.restrict (Ioi B)).prod μY)
    MemLp K 2 ν ∧
      (∫ p, ‖K p‖ ^ 2 ∂ν) ≤ C^2 * (A ^ (1-2*r) / (2*r-1)) * (B ^ (1-2*r) / (2*r-1)) := by
  dsimp only at hK hBound ⊢
  let μA := (volume : Measure ℝ).restrict (Ioi A)
  let μB := (volume : Measure ℝ).restrict (Ioi B)
  let νA := μA.prod μX
  let νB := μB.prod μY
  let ν := νA.prod νB
  let f (x : ℝ) := x ^ (-2*r)
  let F (p : (ℝ × X) × (ℝ × Y)) := C^2 * (f p.1.1 * f p.2.1)
  have hpow : -2*r < -1 := by linarith
  have hfA : Integrable f μA := integrableOn_Ioi_rpow_of_lt hpow hA
  have hfB : Integrable f μB := integrableOn_Ioi_rpow_of_lt hpow hB
  have hFA : Integrable (fun p : ℝ × X => f p.1) νA := hfA.comp_fst μX
  have hFB : Integrable (fun p : ℝ × Y => f p.1) νB := hfB.comp_fst μY
  have hFi : Integrable F ν := (hFA.mul_prod hFB).const_mul (C^2)
  have hAae : ∀ᵐ p ∂ν, A < p.1.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := νA) (ν := νB)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := μA) (ν := μX)).ae
        (ae_restrict_mem measurableSet_Ioi))
  have hBae : ∀ᵐ p ∂ν, B < p.2.1 :=
    (Measure.quasiMeasurePreserving_snd (μ := νA) (ν := νB)).ae
      ((Measure.quasiMeasurePreserving_fst (μ := μB) (ν := μY)).ae
        (ae_restrict_mem measurableSet_Ioi))
  have hP (a : ℝ) (ha : 0 ≤ a) : (a ^ (-r)) ^ 2 = f a := by
    change (a ^ (-r)) ^ 2 = a ^ (-2*r)
    rw [← Real.rpow_natCast,← Real.rpow_mul ha]
    congr 1
    push_cast
    ring
  have hNorm : ∀ᵐ p ∂ν, ‖K p‖^2 ≤ F p := by
    filter_upwards [hBound,hAae,hBae] with p hp ha hb
    have hL : 0 ≤ p.1.1 := (hA.trans ha).le
    have hR : 0 ≤ p.2.1 := (hB.trans hb).le
    calc
      _ ≤ (C * p.1.1^(-r) * p.2.1^(-r))^2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
      _ = _ := by dsimp only [F]; rw [mul_pow,mul_pow,hP _ hL,hP _ hR]; ring
  have hKi : Integrable (fun p => ‖K p‖^2) ν := by
    apply hFi.mono' (hK.norm.pow 2)
    filter_upwards [hNorm] with p hp
    change ‖‖K p‖ ^ 2‖ ≤ F p
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp
  change MemLp K 2 ν ∧ _
  refine ⟨(memLp_two_iff_integrable_sq_norm hK).mpr hKi,?_⟩
  calc
    _ ≤ ∫ p, F p ∂ν := integral_mono_ae hKi hFi hNorm
    _ = C^2 * ((∫ p : ℝ × X, f p.1 ∂νA) * (∫ p : ℝ × Y, f p.1 ∂νB)) := by
      unfold F ν
      rw [integral_const_mul]
      exact congrArg (fun x : ℝ => C ^ 2 * x)
        (integral_prod_mul (μ := νA) (ν := νB) (fun p : ℝ × X => f p.1)
          (fun p : ℝ × Y => f p.1))
    _ = _ := by
      rw [integral_prod _ hFA,integral_prod _ hFB]
      simp only [integral_const,probReal_univ,one_smul]
      dsimp only [f,μA,μB]
      rw [integral_Ioi_rpow_of_lt hpow hA,integral_Ioi_rpow_of_lt hpow hB]
      have hRadial (a : ℝ) :
          -a ^ (-2 * r + 1) / (-2 * r + 1) =
            a ^ (1 - 2 * r) / (2 * r - 1) := by
        rw [show -2 * r + 1 = 1 - 2 * r by ring]
        conv_lhs => rw [show 1 - 2 * r = -(2 * r - 1) by ring,
          neg_div_neg_eq]
        rw [show -(2 * r - 1) = 1 - 2 * r by ring]
      rw [hRadial A,hRadial B,mul_assoc]

end WP.V5.Spectral.SchulzeExact

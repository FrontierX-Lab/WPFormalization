import Papers.WP.Proof.Analysis.KernelGrowth
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.ProfileBox
import Papers.WP.Proof.Geometry.SimpleSmallWaist.FullL1

/-! A global length bound for the literal positive-density simple limit.
The original Bessel factorial series and actual planar cap coefficients
supply an exponential envelope; no new limiting-density premise is used. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
open scoped BigOperators Topology
namespace WP.V5.Stage1.RegularizedHeat.SimpleHeat
open WP WP.Analysis WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.CoefficientsVolume.PlanarCap
open WP.V5.CoefficientsVolume.Continuation

lemma actual_I0_real_le_exp_abs (x : ℝ) : (I₀ (x : ℂ)).re ≤ Real.exp |x| := by
  rw [I₀_eq_derivX]
  apply (Complex.re_le_norm _).trans
  have h := derivX_norm_growth (-((x : ℂ) / 2) ^ 2)
  have he : 2 * Real.sqrt ‖-((x : ℂ) / 2) ^ 2‖ = |x| := by
    rw [norm_neg, norm_pow, norm_div]
    norm_num only [Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |x| / 2)]
    ring
  simpa only [he] using h

lemma actual_boundaryFactor_le_exp (Y L : ℝ) (hY : Y ∈ Icc (0 : ℝ) y₀)
    (hL : 0 ≤ L) : boundaryFactor Y L ≤ Real.exp (L / 2) := by
  have hD : 0 ≤ Delta Y := by
    have h := (closed_stationary_bounds Y hY).1
    unfold Delta
    linarith
  have hp := Real.pi_pos
  have hpoint (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) :
      (I₀ ((L / Real.pi * Real.sqrt (T Y - Delta Y * s ^ 2) : ℝ) : ℂ)).re ≤
        Real.exp (L / 2) := by
    apply (actual_I0_real_le_exp_abs _).trans
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ L / Real.pi * Real.sqrt _)]
    have hb : T Y - Delta Y * s ^ 2 ≤ Real.pi ^ 2 / 4 := by
      nlinarith [(closed_stationary_bounds Y hY).2, mul_nonneg hD (sq_nonneg s)]
    have hsqrt : Real.sqrt (T Y - Delta Y * s ^ 2) ≤ Real.pi / 2 :=
      (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
    have hm := mul_le_mul_of_nonneg_left hsqrt (div_nonneg hL hp.le)
    convert hm using 1
    field_simp
  have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((boundary_integrand_continuous Y L).intervalIntegrable 0 1)
    (intervalIntegrable_const (c := Real.exp (L / 2))) hpoint
  simpa only [boundaryFactor, Complex.ofReal_mul, Complex.ofReal_div,
    intervalIntegral.integral_const, sub_zero, one_smul] using h

lemma literal_positive_planar_density_exponential_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (lam : ℝ) (hlam : 0 < lam) :
    ∃ D : ℝ, 0 < D ∧ ∀ L : ℝ, 0 ≤ L →
      0 ≤ positivePlanarDensity P G lam L ∧
        positivePlanarDensity P G lam L ≤ D * Real.exp L := by
  let x := XR (densityY lam)
  have hx : x ∈ Ioo (0 : ℝ) xCritical := by
    have h := (Analysis.physicalDensitySaddle_spec (lam / 2) (by positivity)).1
    simpa only [show 2 * (lam / 2) = lam by ring] using h
  have hY : densityY lam ∈ Icc (0 : ℝ) y₀ :=
    ⟨(Analysis.densityY_spec lam hlam.le).1.1, (Analysis.densityY_spec lam hlam.le).1.2.le⟩
  let a := lam / ((2 * Real.pi ^ 2) * x)
  let b := markedF P 0 1 x
  have ha : 0 < a := by exact div_pos hlam (mul_pos (by positivity) hx.1)
  refine ⟨a * (|b| + 1), by positivity, ?_⟩
  intro L hL
  have hs := cap_real_hasSum P G L x hL ⟨hx.1.le, hx.2⟩
  have hcap : 0 ≤ (planarCapSeries P G L x).re := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg (fun j => mul_nonneg (cap_coefficient_nonneg P G L j)
      (pow_nonneg hx.1.le _))
  have hb := (planar_cap_series_properties_proof P G L hL).2 x ⟨hx.1.le, hx.2⟩ |>.2
  have hcap' : (planarCapSeries P G L x).re ≤ Real.exp (L / 2) * (|b| + 1) :=
    hb.trans (mul_le_mul_of_nonneg_left (by change b ≤ |b| + 1; linarith [le_abs_self b])
      (Real.exp_pos _).le)
  change 0 ≤ a * boundaryFactor (densityY lam) L * (planarCapSeries P G L x).re ∧
    a * boundaryFactor (densityY lam) L * (planarCapSeries P G L x).re ≤ _
  refine ⟨mul_nonneg (mul_nonneg ha.le (boundaryFactor_pos _ _).le) hcap, ?_⟩
  calc
    _ ≤ (a * Real.exp (L / 2)) * (Real.exp (L / 2) * (|b| + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (actual_boundaryFactor_le_exp _ L hY hL) ha.le)
        hcap' hcap (by positivity)
    _ = a * (|b| + 1) * Real.exp L := by
      have he : Real.exp (L / 2) * Real.exp (L / 2) = Real.exp L := by
        rw [← Real.exp_add, show L / 2 + L / 2 = L by ring]
      calc
        _ = a * (|b| + 1) * (Real.exp (L / 2) * Real.exp (L / 2)) := by ring
        _ = _ := by rw [he]

end WP.V5.Stage1.RegularizedHeat.SimpleHeat

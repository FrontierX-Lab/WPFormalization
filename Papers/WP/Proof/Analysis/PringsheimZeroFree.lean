import Math.Analysis.PringsheimShift
import Papers.WP.Proof.Statements.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Zero-free disks from nonnegative reciprocal coefficients

The analytic identity principle identifies a reciprocal Taylor germ on its
full convergence disk. Pringsheim's positive-real singularity then excludes a
radius at or below a positive interval on which the original entire function
has no zero. The resulting strict radius bound proves the closed-disk claim.
-/

noncomputable section
namespace WP.Analysis
open scoped BigOperators Topology NNReal ENNReal
open Filter
set_option maxHeartbeats 1200000

/-- An entire function times the sum of its reciprocal Taylor germ equals one
throughout the germ's full convergence disk. -/
theorem entire_mul_reciprocal_series_eq_one (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt (fun z => (f z)⁻¹) p 0) :
    ∀ z ∈ Metric.eball (0 : ℂ) p.radius, f z * p.sum z = 1 := by
  have hpos := hp.radius_pos
  obtain ⟨r, hr⟩ := hp
  have hloc : (fun z => f z * p.sum z) =ᶠ[nhds 0] (fun _ => 1) := by
    have hne : ∀ᶠ z in nhds (0 : ℂ), f z ≠ 0 :=
      (hf.continuous.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hf0
    filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos, hne] with z hz hzn
    rw [← hr.sum hz, zero_add, mul_inv_cancel₀ hzn]
  have hmul : AnalyticOnNhd ℂ (fun z => f z * p.sum z) (Metric.eball 0 p.radius) :=
    fun z hz => (hf.analyticAt z).mul (p.analyticOnNhd z hz)
  exact hmul.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    Metric.isPreconnected_eball (by simpa using hpos) hloc

/-- The reciprocal Taylor germ represents the actual reciprocal on its full
convergence disk, including when the radius is infinite. -/
theorem entire_reciprocal_hasFPowerSeriesOnBall (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf0 : f 0 ≠ 0) (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt (fun z => (f z)⁻¹) p 0) :
    HasFPowerSeriesOnBall (fun z => (f z)⁻¹) p 0 p.radius := by
  refine ⟨le_rfl, hp.radius_pos, ?_⟩
  intro z hz
  have hmul := entire_mul_reciprocal_series_eq_one f hf hf0 p hp z hz
  have hne : f z ≠ 0 := by
    intro h
    simp [h] at hmul
  have heq : (f z)⁻¹ = p.sum z := by
    apply mul_left_cancel₀ hne
    rw [mul_inv_cancel₀ hne]
    exact hmul.symm
  rw [zero_add, heq]
  exact p.hasSum hz

/-- The original closed-disk zero-free consequence of Pringsheim's theorem. -/
theorem zero_free_disk_of_nonnegative_inverseCoefficients_proved
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (R : ℝ) (hR : 0 ≤ R)
    (hcoeff : ∀ n : ℕ,
      (coeff (fun z => (f z)⁻¹) n).im = 0 ∧
        0 ≤ (coeff (fun z => (f z)⁻¹) n).re)
    (hreal : ∀ x : ℝ, x ∈ Set.Icc 0 R → f x ≠ 0) :
    ∀ z : ℂ, ‖z‖ ≤ R → f z ≠ 0 := by
  have hf0 : f 0 ≠ 0 := by simpa using hreal 0 ⟨le_rfl, hR⟩
  let c : ℕ → ℝ := fun n => (coeff (fun z => (f z)⁻¹) n).re
  have hc (n : ℕ) : 0 ≤ c n := (hcoeff n).2
  have hcast (n : ℕ) : (c n : ℂ) = coeff (fun z => (f z)⁻¹) n := by
    apply Complex.ext
    · rfl
    · simpa using (hcoeff n).1.symm
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (c n : ℂ))
  have hp : HasFPowerSeriesAt (fun z => (f z)⁻¹) p 0 := by
    have h := ((hf.analyticAt 0).inv hf0).hasFPowerSeriesAt
    change HasFPowerSeriesAt (fun z => (f z)⁻¹) (FormalMultilinearSeries.ofScalars ℂ
      (fun n => coeff (fun z => (f z)⁻¹) n)) 0 at h
    simpa only [p, hcast] using h
  have hfull := entire_reciprocal_hasFPowerSeriesOnBall f hf hf0 p hp
  let Rn : ℝ≥0 := ⟨R, hR⟩
  have hrad : (Rn : ℝ≥0∞) < p.radius := by
    by_contra hn
    have hle : p.radius ≤ (Rn : ℝ≥0∞) := le_of_not_gt hn
    have hfin : p.radius ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
    let ρ : ℝ≥0 := p.radius.toNNReal
    have hρrad : p.radius = (ρ : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
    have hρpos : 0 < ρ := by
      have hpos := hp.radius_pos
      rw [hρrad] at hpos
      exact_mod_cast hpos
    have hρR : (ρ : ℝ) ≤ R := by
      rw [hρrad] at hle
      exact_mod_cast hle
    have hρf : f (ρ : ℂ) ≠ 0 := hreal ρ ⟨ρ.property, hρR⟩
    have ha : AnalyticAt ℂ (fun z => (f z)⁻¹) (ρ : ℂ) := (hf.analyticAt _).inv hρf
    have hfρ := hfull
    rw [hρrad] at hfρ
    exact nonnegative_series_not_analytic_at_radius c hc ρ hρpos hρrad
      (fun z => (f z)⁻¹) hfρ ha
  intro z hz hzero
  have hzrad : (‖z‖₊ : ℝ≥0∞) < p.radius :=
    lt_of_le_of_lt (by exact_mod_cast hz) hrad
  have hmul := entire_mul_reciprocal_series_eq_one f hf hf0 p hp z
    (mem_eball_zero_iff.mpr hzrad)
  simp [hzero] at hmul

end WP.Analysis

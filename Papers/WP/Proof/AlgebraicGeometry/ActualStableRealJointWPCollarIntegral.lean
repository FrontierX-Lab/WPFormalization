import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCollarEntropy

/-! The Deligne energy on half collars and entire cusps has one bound independent of the modulus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Boundary

open Physical.Liouville

local notation "R" => ℝ × ℝ

def logPosition (p : R) : ℂ := (p.1 : ℂ) + p.2 * Complex.I

def collarRegion : Set R := Ioi 1 ×ˢ Icc 0 (2 * π)

def collarCap (B : ℝ) := ∫ p in collarRegion, collarMajorant B p.1

theorem collar_majorant (B : ℝ) :
    IntegrableOn (fun p => collarMajorant B p.1) collarRegion := by
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 (2 * π)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h := (collar_majorant_integrable B).mul_prod hi
  rw [Measure.prod_restrict] at h
  rw [IntegrableOn, Measure.volume_eq_prod]
  simp only [mul_one] at h
  exact h

theorem strip_disk (p : R) {w : ℂ} (hw : w ∈ Metric.ball (logPosition p) p.1) :
    0 < w.re ∧ w.re < 2 * p.1 := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hr := lt_of_le_of_lt (Complex.abs_re_le_norm _) hw
  have he : (logPosition p).re = p.1 := by simp [logPosition]
  rw [Complex.sub_re, he, abs_lt] at hr
  constructor <;> linarith

def collarDensity (φ b : R → ℝ) (p : R) := (φ p - b p) * Real.exp (φ p)

theorem collar_integral {B : ℝ} (hB : 0 ≤ B) {s : Set R} (hs : MeasurableSet s)
    (hu : s ⊆ collarRegion) {φ b : R → ℝ} (hφ : ContinuousOn φ s)
    (hb : ContinuousOn b s) (hv : ∀ p ∈ s, ‖b p‖ ≤ B)
    {U : Set ℂ} {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g U) (hi : ∀ w ∈ U, 0 < (g w).im)
    (hw : ∀ p ∈ s, ∀ w : ℂ, 0 < w.re → w.re < 2 * p.1 → w ∈ U)
    (hp : ∀ p ∈ s, PullMetric (φ p) g (logPosition p)) :
    IntegrableOn (collarDensity φ b) s ∧
      ‖∫ p in s, collarDensity φ b p‖ ≤ collarCap B := by
  have hc := collar_majorant B
  have he : ∀ᵐ p ∂volume.restrict s,
      ‖collarDensity φ b p‖ ≤ collarMajorant B p.1 := by
    filter_upwards [ae_restrict_mem hs] with p h
    have h₁ : 1 < p.1 := (hu h).1
    have h₂ : Metric.ball (logPosition p) p.1 ⊆ U := fun w hz =>
      hw p h w (strip_disk p hz).1 (strip_disk p hz).2
    exact collar_entropy (zero_lt_one.trans h₁) (hd.mono h₂) (fun w hz => hi w (h₂ hz))
      (hp p h) (hv p h)
  have hm : ContinuousOn (collarDensity φ b) s := (hφ.sub hb).mul
    (Real.continuous_exp.comp_continuousOn hφ)
  refine ⟨(hc.mono_set hu).mono' (hm.aestronglyMeasurable hs) he,
    (norm_integral_le_of_norm_le (hc.mono_set hu) he).trans ?_⟩
  refine setIntegral_mono_set hc ?_ (Eventually.of_forall fun _ h => hu h)
  have hs' : MeasurableSet collarRegion := measurableSet_Ioi.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem hs'] with p hp'
  have ht : 1 < p.1 := hp'.1
  have : 0 < p.1 := zero_lt_one.trans ht
  change 0 ≤ collarMajorant B p.1
  unfold collarMajorant collarPower
  positivity

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

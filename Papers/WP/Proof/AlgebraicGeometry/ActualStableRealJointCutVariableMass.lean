import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroAngular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutVariableMeasurable

/-! Point-dependent widths make a horizontal curvature correction integrable. -/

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


open ContinuousAlternatingMap
namespace Boundary


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀

open Surgery

variable {κ : Type} [Fintype κ]

def AdmissibleWidths (w : Cutoff (domains hr)) (a : κ → ℝ) (μ : κ → V → ℝ) (δ : ℕ → V → κ → ℝ) (A
  : V → κ → Alt d₀ 2) : Prop :=
  (∀ j i, Measurable (fun x => δ j x i)) ∧
  (∀ j, ∀ x ∈ smoothPart hr w, ∀ i, 0 < δ j x i ∧ δ j x i ≤ a i / 2) ∧
  (∀ x ∈ smoothPart hr w, ∀ i, Tendsto (fun j => δ j x i) atTop (𝓝[>] (0 : ℝ))) ∧
  (∀ i, AEStronglyMeasurable (fun x => A x i)
    (volume.restrict (smoothPart hr w ∩ μ i ⁻¹' Ico (a i / 2) (a i)))) ∧
  ∃ B : κ → ℝ, (∀ i, 0 ≤ B i) ∧
    ∀ j, ∀ x ∈ smoothPart hr w, ∀ i, μ i x ∈ Ico (a i / 2) (a i) → δ j x i * ‖A x i‖ ≤ B i

theorem varied_mass (N : Scalar hr 0) (H : Height hr) (w : Cutoff (domains hr))
    (h : UniformPerturbations N H w)
    (a : κ → ℝ) (μ : κ → V → ℝ) (δ : ℕ → V → κ → ℝ)
    (A : V → κ → Alt d₀ 2) (hm : ∀ i, Measurable (μ i))
    (hb : AdmissibleWidths w a μ δ A)
    (Ω : ℕ → V → Alt d₀ 2)
    (hΩ : ∀ j, AEStronglyMeasurable (Ω j) (volume.restrict (smoothPart hr w)))
    (hL : ∀ x ∈ smoothPart hr w, ∀ᶠ j in atTop, Ω j x = N.metrics.curvature 0 w.target x)
    (hT : ∀ j, ∀ x ∈ smoothPart hr w, ∃ k,
      Ω j x = (regular hr 0 ((N.metrics.gauge 0 H).truncate k)).val.val w.target x) :
    Tendsto (fun j => ∫ x, varied a μ (δ j) w.realWeight (Ω j) A x) atTop
      (𝓝 (∫ x, (retained a μ).indicator
        (fun y => w.realWeight y * liouville (N.metrics.curvature 0 w.target y)) x)) := by
  obtain ⟨hd, hp, hl, hA, B, hB, hq⟩ := hb
  obtain ⟨b, hb, hn, hv⟩ := h (∑ i, B i) (Finset.sum_nonneg fun i _ => hB i)
  obtain ⟨C, hC, hc⟩ := mask_bound a μ
  obtain ⟨c, hw⟩ := w.compactReal.exists_bound_of_continuousOn w.smoothReal.continuous.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun x => C * (|c| * b x))
    ?_ ((hb.const_mul |c|).const_mul C) ?_ ?_
  · intro j
    have ht := smooth_measurable hr w
    have hm' := varied_measurable ht hm (hd j) w.smoothReal.continuous.measurable
      (hΩ j) hA (hp j)
    refine ((aestronglyMeasurable_indicator_iff ht).mpr hm').congr ?_
    filter_upwards [smooth_full hr w] with x hx
    by_cases hs : x ∈ smoothPart hr w
    · exact indicator_of_mem hs _
    have hz : w.realWeight x = 0 := by
      by_contra hn
      exact hs (hx (w.supportReal hn))
    rw [indicator_of_notMem hs, varied, hz, zero_mul, mul_zero]
  · intro j
    filter_upwards [smooth_full hr w] with x hx
    have hpos := mul_nonneg hC (mul_nonneg (abs_nonneg c) (hn x))
    by_cases hw' : w.realWeight x = 0
    · rw [varied, hw', zero_mul, mul_zero, norm_zero]
      exact hpos
    by_cases hz : mask a (δ j x) μ x = 0
    · rw [varied, hz, zero_mul, norm_zero]
      exact hpos
    obtain ⟨k, hk⟩ := hT j x (hx (w.supportReal hw'))
    have hs := hx (w.supportReal hw')
    have ha := variety_bound a μ (δ j) A x (fun i => (hp j x hs i).1)
      (fun i => (hp j x hs i).2) hB (hq j x hs) hz
    rw [varied, norm_mul, norm_mul, hk]
    exact mul_le_mul (hc _ _) (mul_le_mul ((hw _ hs.1).trans (le_abs_self c))
      (hv x hs k _ ha) (norm_nonneg _) (abs_nonneg _)) (by positivity) hC
  filter_upwards [smooth_full hr w] with x hx
  by_cases hw' : w.realWeight x = 0
  · apply tendsto_nhds_of_eventually_eq
    filter_upwards with j
    simp only [varied, hw', Set.indicator, zero_mul, mul_zero, ite_self]
  have hs := hx (w.supportReal hw')
  refine (varied_limit a μ δ w.realWeight (N.metrics.curvature 0 w.target) A x (hl x hs)).congr'
    ((hL x hs).mono fun j hj => ?_)
  simp only [varied, hj]

end Boundary
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreOrdinary

/-! The signed vertical curvature of the logarithmic cotangent norm in a holomorphic gauge. -/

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


open Physical.Liouville Relative
variable {d : ℕ}
local notation "B" => Model d × ℂ
local notation "J" => Hermitian.J d
local notation "K" => prodJ (J)
local notation "u" => ver (Model d) 1
local notation "v" => ver (Model d) Complex.I
variable {z : ℂ} {φ : Model d × ℂ → ℝ} {p : Model d × ℂ}

theorem vertical_area (hs : ContDiff ℝ ∞ φ) (hp : HalfPlaneMetric φ p) :
    hessian K (-φ) u v p = Real.exp (φ p) / π := by
  have he := hyperbolic_chart hs hp
  have ha : (K) u = v := Prod.ext (map_zero (J)) (mul_one _)
  have hb : (K) v = -u := Prod.ext ((map_zero (J)).trans neg_zero.symm) Complex.I_mul_I
  have hh := hessian_rotate (K) hs u u (x := p) (by rw [ha,hb])
  have hz : pair (K) u = (u,v) := Prod.ext rfl ha
  rw [ha,hz,he.2.2.self_of_nhds,area_ofReal,Complex.ofReal_re] at hh
  rw [hessian_opposite,hh,neg_div,neg_neg]

theorem logarithmic_area {w : B → ℝ} {c : B → ℂ} (hs : ContDiff ℝ ∞ φ)
    (hp : HalfPlaneMetric φ p) (hw : ContDiff ℝ ∞ w) (hc : AnalyticAt ℂ c p)
    (hn : c p ≠ 0) (he : ∀ᶠ y in 𝓝 p,
      w y = Real.log (Complex.normSq (c y) / (2 * Real.exp (φ y)))) :
    hessian K w u v p = Real.exp (φ p) / π := by
  let b : ℂ := Real.sqrt 2
  have hb : Complex.normSq b = 2 := by
    rw [show b = (Real.sqrt 2 : ℂ) from rfl, Complex.normSq_ofReal]
    exact (pow_two (Real.sqrt 2)).symm.trans (Real.sq_sqrt (by norm_num))
  have hn' : c p / b ≠ 0 := div_ne_zero hn (Complex.normSq_pos.mp (by rw [hb]; norm_num))
  have hg : Physical.Liouville.Gauge K (-φ) w id p := by
    apply gauge_of_unit (c := fun y => c y / b) hc.div_const hn'
    filter_upwards [he,hc.continuousAt.eventually_ne hn] with y hy hy'
    have hi := (Complex.normSq_pos.mpr hy').ne'
    rw [id_eq, hy, map_div₀, hb, Real.log_div hi (by norm_num),
      Real.log_div hi (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Pi.neg_apply]
    ring
  have h := gauge_pull hg hs.neg hw (Eventually.of_forall fun _ => contDiffAt_id)
    (Eventually.of_forall fun y t => by rw [fderiv_id]; rfl) u v
  rw [fderiv_id] at h
  exact h.symm.trans (vertical_area hs hp)

theorem read_vertical {f : Model d → ℝ} {H : ℂ → Model d}
    {a : ℂ → ℝ} {c b : ℂ → ℂ} (hh : AnalyticAt ℂ H z)
    (hf : ∀ᶠ w in 𝓝 (H z), ContDiffAt ℝ ∞ f w)
    (ha : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ a w)
    (hb : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ b w ∧ PullMetric (a w) b w)
    (hc : AnalyticAt ℂ c z) (hn : c z ≠ 0)
    (he : ∀ᶠ w in 𝓝 z, f (H w) = Real.log (Complex.normSq (c w) / (2 * Real.exp (a w)))) :
    hessian (J) f (fderiv ℝ H z 1) (fderiv ℝ H z Complex.I) (H z) =
      Real.exp (a z) / π := by
  let q : B := (0,z)
  let α : B → ℂ := Prod.snd
  have hα : AnalyticAt ℂ α q := analyticAt_snd
  have hα' : ∀ p, ContDiffAt ℝ ∞ α p := fun _ => contDiffAt_snd
  have hq : Tendsto α (𝓝 q) (𝓝 z) := hα.continuousAt.tendsto
  let L := H ∘ α
  have hl : AnalyticAt ℂ L q := hh.comp hα
  obtain ⟨g,hg,hg'⟩ := extend_germ (p := q) (f := a ∘ α)
    ((hq.eventually ha).mono fun _ h => h.comp _ (hα' _))
  obtain ⟨w,hw,hw'⟩ := extend_germ (p := q) (f := f ∘ L)
    (((hl.continuousAt.eventually hf).and hl.eventually_analyticAt).mono fun _ h =>
      h.1.comp _ (h.2.contDiffAt.restrict_scalars ℝ))
  have hp : HalfPlaneMetric g q := by
    refine ⟨b ∘ α, ?_⟩
    filter_upwards [hg', hq.eventually hb] with y hy hy'
    rw [hy]
    exact ⟨(hy'.1.contDiffAt.restrict_scalars ℝ).comp _ (hα' _), hy'.2⟩
  have hv := logarithmic_area hg hp hw (hc.comp hα) hn (by
    filter_upwards [hg', hw', hq.eventually he] with y hy ht he'
    rw [ht, hy]
    exact he')
  have hd := local_pull («J» := K) (I := J) hw' hw.contDiffAt hf
    (hl.eventually_analyticAt.mono fun _ h => h.contDiffAt.restrict_scalars ℝ)
    (hl.eventually_analyticAt.mono fun y h t => by
      rw [h.differentiableAt.fderiv_restrictScalars ℝ]
      exact map_smul (fderiv ℂ L y) Complex.I t) u v
  have hf' : HasFDerivAt α (ContinuousLinearMap.snd ℝ (Model d) ℂ) q := hasFDerivAt_snd
  have hs := ((hh.differentiableAt.restrictScalars ℝ).hasFDerivAt.comp q hf').fderiv
  rw [hd, show fderiv ℝ L q = _ from hs, hg'.self_of_nhds] at hv
  exact hv

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

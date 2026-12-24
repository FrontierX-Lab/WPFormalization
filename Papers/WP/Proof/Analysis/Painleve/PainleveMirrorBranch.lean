import Papers.WP.Proof.Analysis.Painleve.PainleveMirrorInverse
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
namespace WP.Analysis.PainleveMirror
open Filter
open scoped Topology

/-- A genuine local inverse-square-root branch at an arbitrary nonzero complex
value, including values on the negative real axis. Only the ratio near one is
required to avoid the principal branch cut. -/
def localTheta (u : ℂ → ℂ) (p z : ℂ) : ℂ :=
  (u p) ^ (-(1 / 2 : ℂ)) * (u z / u p) ^ (-(1 / 2 : ℂ))

theorem toPainleve_localTheta {u : ℂ → ℂ} {p : ℂ} (hp : u p ≠ 0) :
    toPainleve (localTheta u p) = u := by
  funext z
  simp only [toPainleve, localTheta, mul_zpow, ← Complex.cpow_mul_int]
  norm_num
  exact mul_div_cancel₀ _ hp

theorem localTheta_ne_zero {u : ℂ → ℂ} {p z : ℂ} (hp : u p ≠ 0) (hz : u z ≠ 0) :
    localTheta u p z ≠ 0 := by
  apply mul_ne_zero
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz hp))

theorem localTheta_analytic {u : ℂ → ℂ} {p : ℂ} (hu : AnalyticAt ℂ u p) (hp : u p ≠ 0) :
    AnalyticAt ℂ (localTheta u p) p := by
  have hratio : AnalyticAt ℂ (fun z => u z / u p) p := hu.div analyticAt_const hp
  have hcut : u p / u p ∈ Complex.slitPlane := by simp [hp]
  exact analyticAt_const.mul (hratio.cpow analyticAt_const hcut)

/-- Actual analytic mirror coordinates exist locally at every nonzero finite
value of an actual PI solution. This is a coordinate construction, not a uniform
radius estimate for the mirror differential equation. -/
theorem exists_local_mirror_coordinates {u : ℂ → ℂ} {p : ℂ}
    (hu : AnalyticAt ℂ u p) (hp : u p ≠ 0)
    (hode : ∀ᶠ z in 𝓝 p, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z) :
    ∃ r : ℝ, 0 < r ∧ ∃ t q : ℂ → ℂ,
      AnalyticOnNhd ℂ t (Metric.ball p r) ∧ AnalyticOnNhd ℂ q (Metric.ball p r) ∧
      (∀ z, toPainleve t z = u z) ∧
      ∀ z ∈ Metric.ball p r, t z ≠ 0 ∧
        HasDerivAt t (thetaField z (t z) (q z)) z ∧
        HasDerivAt q (xiField z (t z) (q z)) z := by
  let t := localTheta u p
  let q := fromPainleveXi t
  have ht : AnalyticAt ℂ t p := localTheta_analytic hu hp
  have ht₀ : t p ≠ 0 := localTheta_ne_zero hp hp
  have hq : AnalyticAt ℂ q p := fromPainleveXi_analytic ht ht₀
  have heq : toPainleve t = u := toPainleve_localTheta hp
  have hevent : ∀ᶠ z in 𝓝 p,
      AnalyticAt ℂ t z ∧ AnalyticAt ℂ q z ∧ t z ≠ 0 ∧
      HasDerivAt t (thetaField z (t z) (q z)) z ∧
      HasDerivAt q (xiField z (t z) (q z)) z := by
    filter_upwards [ht.eventually_analyticAt, hq.eventually_analyticAt,
      ht.continuousAt.eventually_ne ht₀, hode] with z htz hqz ht₀z hoz
    have h := inverse_satisfies_mirror htz ht₀z (by simpa only [heq] using hoz)
    exact ⟨htz, hqz, ht₀z, h⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨r, hr, t, q, ?_, ?_, fun z => congr_fun heq z, ?_⟩
  · exact fun z hz => (hball (Metric.mem_ball.mp hz)).1
  · exact fun z hz => (hball (Metric.mem_ball.mp hz)).2.1
  · exact fun z hz => (hball (Metric.mem_ball.mp hz)).2.2

end WP.Analysis.PainleveMirror

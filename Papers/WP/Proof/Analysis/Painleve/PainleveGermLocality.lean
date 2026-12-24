import Papers.WP.Proof.Analysis.Painleve.MeromorphicNormalIdentity
import Mathlib.Topology.Germ
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section
namespace WP.Analysis.PainleveGerms
open Set Filter
open scoped Topology

/-- A genuine local canonical meromorphic PI solution. The equation is imposed
only at analytic points, while the normal form fixes the values at poles. -/
def Valid (f : ℂ → ℂ) (p : ℂ) : Prop :=
  MeromorphicNFAt f p ∧ ∀ᶠ z in 𝓝 p,
    AnalyticAt ℂ f z → deriv (deriv f) z = 6 * f z ^ 2 - 6*z

/-- Validity depends on the actual full function germ, including pole values. -/
theorem valid_congr {f g : ℂ → ℂ} {p : ℂ} (he : f =ᶠ[𝓝 p] g) :
    Valid f p ↔ Valid g p := by
  have hforward : ∀ {f g : ℂ → ℂ}, f =ᶠ[𝓝 p] g → Valid f p → Valid g p := by
    intro f g hfg hf
    refine ⟨(meromorphicNFAt_congr hfg).mp hf.1, ?_⟩
    filter_upwards [hf.2, hfg.eventually_nhds] with z hz hzg
    intro hag
    have hzg' : f =ᶠ[𝓝 z] g := hzg
    have haf := (analyticAt_congr hzg).mpr hag
    rw [← hzg'.deriv.deriv_eq, ← hzg'.eq_of_nhds]
    exact hz haf
  exact ⟨hforward he, hforward he.symm⟩

/-- Canonical meromorphicity at a point persists throughout a neighborhood. -/
theorem normal_form_eventually {f : ℂ → ℂ} {p : ℂ} (hf : MeromorphicNFAt f p) :
    ∀ᶠ z in 𝓝 p, MeromorphicNFAt f z := by
  have h := hf.meromorphicAt.eventually_analyticAt
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz
  by_cases he : z = p
  · simpa only [he] using hf
  · exact (hz he).meromorphicNFAt

/-- The valid points of an actual representative form an open set. -/
theorem valid_eventually {f : ℂ → ℂ} {p : ℂ} (hf : Valid f p) :
    ∀ᶠ z in 𝓝 p, Valid f z := by
  filter_upwards [normal_form_eventually hf.1, hf.2.eventually_nhds] with z hNF ho
  exact ⟨hNF,ho⟩

theorem isOpen_valid (f : ℂ → ℂ) : IsOpen {p | Valid f p} :=
  isOpen_iff_mem_nhds.mpr fun _ hp => valid_eventually hp

/-- Every actual valid germ has a genuine common disk of valid representatives. -/
theorem exists_valid_ball {f : ℂ → ℂ} {p : ℂ} (hf : Valid f p) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball p r, Valid f z := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (valid_eventually hf)
  exact ⟨r,hr,fun _ hz => h (Metric.mem_ball.mp hz)⟩

/-- A valid representative satisfies the original PI equation at each of its
analytic points, with no additional differential-equation assumption. -/
theorem valid_ode {f : ℂ → ℂ} {p : ℂ} (hf : Valid f p) (ha : AnalyticAt ℂ f p) :
    deriv (deriv f) p = 6*f p^2-6*p := hf.2.self_of_nhds ha

end WP.Analysis.PainleveGerms

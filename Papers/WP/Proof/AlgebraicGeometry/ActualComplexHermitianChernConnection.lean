import Papers.WP.Proof.AlgebraicGeometry.ActualComplexChernProjection

/-! A smooth positive Hermitian norm produces the genuine Chern connection
on a holomorphic line of the complex diagram. No invariant nonvanishing
local vector on a chart with stabilizers is required. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology
open Filter ContinuousAlternatingMap
open scoped ContDiff Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

namespace Hermitian

variable {d : ℕ}
local notation "E" => Model d
local notation "Form" => E [⋀^Fin 1]→L[ℝ] ℂ

def form (h : E → ℝ) (x : E) : Form :=
  project d (complexLineGaugeForm (fun z => (h z : ℂ)) x)

theorem smooth {h : E → ℝ} {x : E} (hs : ContDiffAt ℝ ∞ h x) (hp : 0 < h x) :
    ContDiffAt ℝ ∞ (form h) x := by
  have hc : ContDiffAt ℝ ∞ (fun z => (h z : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hs
  exact (project d).contDiff.contDiffAt.comp x
    (contDiffAt_complexLineGaugeForm hc (Complex.ofReal_ne_zero.mpr hp.ne'))

theorem change {h k : E → ℝ} {g : E → ℂ} {f : E → E} {x : E}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) (h₀ : g x ≠ 0)
    (hk : DifferentiableAt ℝ k (f x)) (hp : 0 < k (f x))
    (he : ∀ᶠ z in 𝓝 x, h z = Complex.normSq (g z) * k (f z)) :
    form h x = (form k (f x)).compContinuousLinearMap (fderiv ℝ f x) +
      complexLineGaugeForm g x := by
  let c : E → ℂ := fun z => conj (g z)
  let K : E → ℂ := fun z => (k z : ℂ)
  have ha : (fun z => (h z : ℂ)) =ᶠ[𝓝 x] fun z => g z * c z * K (f z) := by
    filter_upwards [he] with z hz
    simp only [hz, Complex.ofReal_mul, c, K, Complex.mul_conj]
  have hc : DifferentiableAt ℝ c x :=
    Complex.conjCLE.differentiableAt.comp x (hg.restrictScalars ℝ)
  have hc' : c x ≠ 0 := by simpa [c] using h₀
  have hK : DifferentiableAt ℝ K (f x) := Complex.ofRealCLM.differentiableAt.comp (f x) hk
  have hK' : K (f x) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have h₁ : complexLineGaugeForm (fun z => (h z : ℂ)) x =
      complexLineGaugeForm (fun z => g z * c z * K (f z)) x := by
    unfold complexLineGaugeForm
    rw [ha.fderiv_eq, ha.self_of_nhds]
  unfold form
  rw [h₁, complexLineGaugeForm_mul_pullback f (fun z => g z * c z) K
    (hf.restrictScalars ℝ) ((hg.restrictScalars ℝ).mul hc) hK (mul_ne_zero h₀ hc') hK',
    complexLineGaugeForm_mul g c (hg.restrictScalars ℝ) hc h₀ hc', map_add, map_add,
    project_pullback hf, gauge g hg, gauge_conj g hg, add_zero, add_comm]

variable {I A : Type} {C : OpenSmoothChartArrows I A (Model d)}

structure Metric (L : OpenComplexLineFrames C) where
  normSq : I → E → ℝ
  positive : ∀ i x, x ∈ C.chart i → 0 < normSq i x
  smooth : ∀ i, ContDiffOn ℝ ∞ (normSq i) (C.chart i)
  compatible : ∀ a x, x ∈ C.overlap a →
    normSq (C.source a) x = Complex.normSq (L.changeFrame a x) *
      normSq (C.target a) (C.arrow a x)

def Metric.connection {L : OpenComplexLineFrames C} (m : Metric L)
    (ha : ∀ a, AnalyticOnNhd ℂ (C.arrow a) (C.overlap a))
    (hl : ∀ a, AnalyticOnNhd ℂ (L.changeFrame a) (C.overlap a)) :
    OpenComplexLineConnection C L where
  localForm i := form (m.normSq i)
  smooth i x hx := (Hermitian.smooth
    ((m.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx))
    (m.positive i x hx)).contDiffWithinAt
  changeLocal a x hx := by
    have hy := C.mapsTo a hx
    apply change (ha a x hx).differentiableAt (hl a x hx).differentiableAt (L.nonzero a x hx)
      (((m.smooth _).contDiffAt ((C.chartOpen _).mem_nhds hy)).differentiableAt (by simp))
      (m.positive _ _ hy)
    filter_upwards [(C.overlapOpen a).mem_nhds hx] with z hz
    exact m.compatible a z hz

end Hermitian

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

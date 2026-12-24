import Papers.WP.Proof.Geometry.ComplexPartial
import Papers.WP.Proof.Analysis.Cohomology.GlobalTensors

/-! The `(1,0)` differential of an actual smooth real function on the original
projective line, glued by its actual holomorphic chart transitions. -/

noncomputable section
open scoped ContDiff Topology Manifold
open Filter Set ContinuousAlternatingMap

namespace WP.Geometry.ConformalChern
open ProjectiveNodal ProjectiveDeRham FubiniStudy SmoothForms

def scalarChart (φ : PLine → ℝ) (i : Bool) : ℂ → ℝ := φ ∘ pointPatch i

theorem scalarChart_smooth (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) :
    ContDiff ℝ ∞ (scalarChart φ i) :=
  (hφ.comp (pointPatch_real_smooth i)).contDiff

theorem scalarChart_change (φ : PLine → ℝ) (i j : Bool) (z : ℂ)
    (hz : z ∈ lineOverlap i j) :
    scalarChart φ i z = scalarChart φ j (lineTransition i j z) := by
  by_cases hij : i = j
  · subst j
    simp [lineTransition]
  · have hz' : z ≠ 0 := by simpa [lineOverlap, hij] using hz
    change φ (pointPatch i z) = φ (pointPatch j (lineTransition i j z))
    simp only [lineTransition, hij, ↓reduceIte]
    rw [pointPatch_change j i (Ne.symm hij) z hz']

theorem scalarChart_derivative_change (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ)
    (i j : Bool) (z : ℂ) (hz : z ∈ lineOverlap i j) :
    fderiv ℝ (scalarChart φ i) z =
      (fderiv ℝ (scalarChart φ j) (lineTransition i j z)).comp
        (fderiv ℝ (lineTransition i j) z) := by
  have he : scalarChart φ i =ᶠ[𝓝 z] scalarChart φ j ∘ lineTransition i j := by
    filter_upwards [(lineOverlap_isOpen i j).mem_nhds hz] with w hw
    exact scalarChart_change φ i j w hw
  rw [he.fderiv_eq]
  exact fderiv_comp z ((scalarChart_smooth φ hφ j).differentiable (by simp)).differentiableAt
    ((lineTransition_smoothAt i j z hz).differentiableAt (by simp))

theorem partialDifferential_chart_change (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ)
    (i j : Bool) (z : ℂ) (hz : z ∈ lineOverlap i j) :
    partialDifferential (scalarChart φ i) z =
      (partialDifferential (scalarChart φ j) (lineTransition i j z)).comp
        (fderiv ℝ (lineTransition i j) z) := by
  unfold partialDifferential
  rw [scalarChart_derivative_change φ hφ i j z hz]
  change complexPart ((Complex.ofRealCLM.comp
      (fderiv ℝ (scalarChart φ j) (lineTransition i j z))).comp
      (fderiv ℝ (lineTransition i j) z)) = _
  by_cases hij : i = j
  · subst j
    have ht : lineTransition i i = id := by funext w; simp [lineTransition]
    rw [ht, fderiv_id]
    simp only [ContinuousLinearMap.comp_id]
  · have hz' : z ≠ 0 := by simpa [lineOverlap, hij] using hz
    have ht : lineTransition i j = (fun w : ℂ => w⁻¹) := by
      funext w
      simp [lineTransition, hij]
    rw [ht]
    rw [fderiv_complex_inverse z hz', complexPart_comp_mul]

def partialChartForm (φ : PLine → ℝ) (i : Bool) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)
    (partialDifferential (scalarChart φ i) z)

theorem partialChartForm_smooth (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) :
    ContDiff ℝ ∞ (partialChartForm φ i) :=
  ((ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff).comp
    (partialDifferential_contDiff _ (scalarChart_smooth φ hφ i))

def projectivePartial (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) : atlasForms 1 :=
  ⟨fun i => ⟨partialChartForm φ i, partialChartForm_smooth φ hφ i⟩, by
    intro i j z hz
    apply ContinuousAlternatingMap.ext
    intro v
    change partialDifferential (scalarChart φ i) z (v 0) =
      partialDifferential (scalarChart φ j) (lineTransition i j z)
        (fderiv ℝ (lineTransition i j) z (v 0))
    rw [partialDifferential_chart_change φ hφ i j z hz]
    rfl⟩

theorem projectivePartial_actual_pullback (φ : PLine → ℝ)
    (hφ : ContMDiff projectiveRealModel 𝓘(ℝ,ℝ) ∞ φ) (i : Bool) (z v : ℂ) :
    globalTensorPatchPullback (projectivePartial φ hφ) i z ![v] =
      ((fderiv ℝ (scalarChart φ i) z v : ℂ) -
        Complex.I * (fderiv ℝ (scalarChart φ i) z (Complex.I * v) : ℂ)) / 2 := by
  rw [globalTensorPatchPullback_eq]
  exact partialDifferential_apply _ _ _

end WP.Geometry.ConformalChern

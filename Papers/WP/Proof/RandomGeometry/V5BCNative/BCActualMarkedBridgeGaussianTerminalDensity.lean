import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianLebesgue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The true Gaussian terminal density after its physical mean and length rescaling. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Pair := ℝ × ℝ
private abbrev ρ : Measure Pair := volume

/-- The true Gaussian limit in its original two real coordinate axes. -/
def actualMarkedBridgeGaussianCoordinateMeasure : Measure Pair :=
  ρ.withDensity fun x => ENNReal.ofReal (actualMarkedBridgeGaussianDensity x)

/-- The true Gaussian after appending a terminal block of scale s and a prior displacement u. -/
def actualMarkedBridgeGaussianTerminalMeasure (s : ℝ) (u : Pair) : Measure Pair :=
  actualMarkedBridgeGaussianCoordinateMeasure.map (fun x => s • x + u)

private theorem measurable_actualDensity : Measurable actualMarkedBridgeGaussianDensity := by
  unfold actualMarkedBridgeGaussianDensity
  fun_prop

private theorem map_terminal_volume {s : ℝ} (hs : 0 < s) (u : Pair) :
    ρ.map (fun x => s • x + u) = ENNReal.ofReal ((s ^ 2)⁻¹) • ρ := by
  have hAdd : Measurable (fun x : Pair => x + u) := by fun_prop
  have hSmul : Measurable (fun x : Pair => s • x) := by fun_prop
  have hDim : Module.finrank ℝ Pair = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  change ρ.map ((fun x : Pair => x + u) ∘ fun x => s • x) = _
  rw [← Measure.map_map hAdd hSmul, Measure.map_addHaar_smul ρ hs.ne', hDim,
    abs_of_nonneg (by positivity), Measure.map_smul _ hAdd.aemeasurable, map_add_right_eq_self ρ u]

/-- Appending the last original Gaussian block changes its density by the exact two-dimensional
Jacobian and evaluates it at the original residual terminal displacement. -/
theorem actualMarkedBridgeGaussianTerminalMeasure_density {s : ℝ} (hs : 0 < s) (u : Pair) :
    actualMarkedBridgeGaussianTerminalMeasure s u =
      ρ.withDensity (fun d => ENNReal.ofReal
        ((s ^ 2)⁻¹ * actualMarkedBridgeGaussianDensity (s⁻¹ • (d - u)))) := by
  let T (x : Pair) := s • x + u
  let U (x : Pair) := s⁻¹ • (x - u)
  let f (x : Pair) := ENNReal.ofReal (actualMarkedBridgeGaussianDensity x)
  have hT : Measurable T := by unfold T; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hUT (x : Pair) : U (T x) = x := by
    unfold U T
    rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  change (ρ.withDensity f).map T = _
  ext E hE
  let g := E.indicator (f ∘ U)
  have hg : Measurable g := ((measurable_actualDensity.ennreal_ofReal).comp hU).indicator hE
  have hComp : (T ⁻¹' E).indicator f = g ∘ T := by
    funext x
    by_cases hx : T x ∈ E
    · simp [g, hx, hUT]
    · simp [g, hx]
  rw [Measure.map_apply hT hE, withDensity_apply _ (hT hE), ← lintegral_indicator (hT hE),
    hComp]
  change (∫⁻ x, g (T x) ∂ρ) = _
  rw [← lintegral_map hg hT, map_terminal_volume hs u, lintegral_smul_measure,
    withDensity_apply _ hE, lintegral_indicator hE]
  change ENNReal.ofReal ((s ^ 2)⁻¹) * (∫⁻ x in E, f (U x) ∂ρ) = _
  have hfU : Measurable (fun x => f (U x)) := measurable_actualDensity.ennreal_ofReal.comp hU
  rw [← lintegral_const_mul _ hfU]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (by positivity)]

end WP.V5.Brownian.BC.OrdinaryOffspring

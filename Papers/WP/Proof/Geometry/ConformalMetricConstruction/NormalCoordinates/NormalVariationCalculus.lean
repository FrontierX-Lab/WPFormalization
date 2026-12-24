import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalExponentialChart
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.GaussVariationAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Calculus of the actual two-parameter variation in an original normal chart. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

/-- The time component of the derivative of a two-parameter chart curve. -/
def variationTimeDerivative (Z : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  fderiv ℝ Z x (1, 0)

/-- The transverse component of the derivative of a two-parameter chart curve. -/
def variationTransverseDerivative (Z : ℝ × ℝ → ℂ) (x : ℝ × ℝ) : ℂ :=
  fderiv ℝ Z x (0, 1)

private theorem hasDerivAt_timeLine (t s : ℝ) :
    HasDerivAt (fun a ↦ (a, s)) ((1, 0) : ℝ × ℝ) t :=
  (hasDerivAt_id t).prodMk (hasDerivAt_const t s)

private theorem hasDerivAt_transverseLine (t s : ℝ) :
    HasDerivAt (fun a ↦ (t, a)) ((0, 1) : ℝ × ℝ) s :=
  (hasDerivAt_const s t).prodMk (hasDerivAt_id s)

theorem hasDerivAt_variationTime {Z : ℝ × ℝ → ℂ} {t s : ℝ}
    (hZ : DifferentiableAt ℝ Z (t, s)) :
    HasDerivAt (fun a ↦ Z (a, s)) (variationTimeDerivative Z (t, s)) t :=
  hZ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timeLine t s)

theorem hasDerivAt_variationTransverse {Z : ℝ × ℝ → ℂ} {t s : ℝ}
    (hZ : DifferentiableAt ℝ Z (t, s)) :
    HasDerivAt (fun a ↦ Z (t, a)) (variationTransverseDerivative Z (t, s)) s :=
  hZ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_transverseLine t s)

set_option maxHeartbeats 600000 in
-- The product parameter space requires separate real-linear derivative synthesis.
theorem hasDerivAt_variation_mixed {Z : ℝ × ℝ → ℂ} {t s : ℝ}
    (hZ : ContDiffAt ℝ ∞ Z (t, s)) :
    ∃ d : ℂ,
      HasDerivAt (fun a ↦ variationTransverseDerivative Z (a, s)) d t ∧
      HasDerivAt (fun a ↦ variationTimeDerivative Z (t, a)) d s := by
  have hD : DifferentiableAt ℝ (fderiv ℝ Z) (t, s) :=
    (hZ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hSym : IsSymmSndFDerivAt ℝ Z (t, s) := hZ.isSymmSndFDerivAt (by simp)
  let d := fderiv ℝ (fderiv ℝ Z) (t, s) (1, 0) (0, 1)
  refine ⟨d, ?_, ?_⟩
  · have hd : HasDerivAt (fun a ↦ fderiv ℝ Z (a, s))
        (fderiv ℝ (fderiv ℝ Z) (t, s) (1, 0)) t :=
      hD.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timeLine t s)
    simpa only [variationTransverseDerivative, add_zero, map_zero] using
      hd.clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))
  · have hd : HasDerivAt (fun a ↦ fderiv ℝ Z (t, a))
        (fderiv ℝ (fderiv ℝ Z) (t, s) (0, 1)) s :=
      hD.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_transverseLine t s)
    simpa only [variationTimeDerivative, d, add_zero, map_zero, hSym.eq (0, 1) (1, 0)] using
      hd.clm_apply (hasDerivAt_const s ((1, 0) : ℝ × ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- The true joint radial variation for the given original normal radius,
in the original chart containing the point being varied. -/
theorem contDiffAt_original_exponential_variation [IsManifold 𝓘(ℂ, ℂ) ω M]
    {p : M} {r : ℝ} (h : IsSmoothExponentialRadius w p r) (i : ℕ) {v u : ℂ} {t s : ℝ}
    (hv : t • (v + s • u) ∈ (tangentBall w p r : Set ℂ))
    (hp : exponential w p (t • (v + s • u)) ∈ (A.chart i).source) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ (A.chart i) (exponential w p (x.1 • (v + x.2 • u))))
      (t, s) := by
  let F : ℝ × ℝ → ℂ := fun x ↦ x.1 • (v + x.2 • u)
  have hF : ContDiff ℝ ∞ F :=
    contDiff_fst.smul (contDiff_const.add (contDiff_snd.smul contDiff_const))
  exact ContDiffAt.comp (f := F) (g := (A.chart i) ∘ exponential w p)
    (t, s) (contDiffAt_original_exponential_on_smooth_radius w h i hv hp) hF.contDiffAt

set_option maxHeartbeats 2000000 in
-- The two mixed derivative appearances use different product-coordinate slices.
/-- Varying the conserved physical energy determines the exact rate of
change of the weighted pairing along the geodesic. -/
theorem hasDerivAt_gauss_variation_of_energy (i : ℕ) {Z : ℝ × ℝ → ℂ} {t s : ℝ}
    (hZ : ContDiffAt ℝ ∞ Z (t, s)) (hW : DifferentiableAt ℝ (w.weight i) (Z (t, s)))
    (hPos : 0 < w.weight i (Z (t, s)))
    (hODE : HasDerivAt (fun a ↦ variationTimeDerivative Z (a, s))
      (geodesicAcceleration w i (Z (t, s)) (variationTimeDerivative Z (t, s))) t)
    {d : ℝ} (hEnergy : HasDerivAt
      (fun a ↦ w.weight i (Z (t, a)) * ‖variationTimeDerivative Z (t, a)‖ ^ 2) d s) :
    HasDerivAt (fun a ↦ w.weight i (Z (a, s)) *
      ⟪variationTimeDerivative Z (a, s), variationTransverseDerivative Z (a, s)⟫_ℝ)
      (d / 2) t := by
  have hDiff : DifferentiableAt ℝ Z (t, s) := hZ.differentiableAt (by simp)
  obtain ⟨u, hMixedT, hMixedS⟩ := hasDerivAt_variation_mixed hZ
  let V := variationTimeDerivative Z (t, s)
  let J := variationTransverseDerivative Z (t, s)
  let m := w.weight i (Z (t, s))
  let D := fderiv ℝ (w.weight i) (Z (t, s))
  have hS : HasDerivAt (fun a ↦ Z (t, a)) J s := hasDerivAt_variationTransverse hDiff
  have hT : HasDerivAt (fun a ↦ Z (a, s)) V t := hasDerivAt_variationTime hDiff
  have hE : HasDerivAt (fun a ↦ w.weight i (Z (t, a)) *
      ‖variationTimeDerivative Z (t, a)‖ ^ 2) (D J * ‖V‖ ^ 2 + m * (2 * ⟪V, u⟫_ℝ)) s :=
    (hW.hasFDerivAt.comp_hasDerivAt s hS).mul hMixedS.norm_sq
  have hd : D J * ‖V‖ ^ 2 + m * (2 * ⟪V, u⟫_ℝ) = d := hE.unique hEnergy
  have hP := hasDerivAt_gauss_variation_pair w i
    (z := fun a ↦ Z (a, s)) (v := fun a ↦ variationTimeDerivative Z (a, s))
    (j := fun a ↦ variationTransverseDerivative Z (a, s)) hT hODE hMixedT hW hPos
  convert hP using 1
  rw [← hd]
  change (D J * ‖V‖ ^ 2 + m * (2 * ⟪V, u⟫_ℝ)) / 2 =
    (D J * ‖V‖ ^ 2 + 2 * m * ⟪V, u⟫_ℝ) / 2
  ring

end WP.V5.Geometry.ConformalNormal.MetricConstruction

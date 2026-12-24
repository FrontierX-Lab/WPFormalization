import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Geodesics
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
set_option autoImplicit false
open Filter InnerProductSpace Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem real_inner_localGradient (f : ℂ → ℝ) (q v : ℂ) :
    ⟪v, localGradient f q⟫_ℝ = fderiv ℝ f q v := by
  let D := fderiv ℝ f q
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have hD : D v = v.re * D 1 + v.im * D Complex.I := by
    nth_rw 1 [hv]
    rw [map_add, map_smul, map_smul]
    rfl
  rw [Complex.inner]
  change (((D 1 : ℂ) + (D Complex.I : ℂ) * Complex.I) * conj v).re = D v
  rw [hD]
  simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem halfLogWeight_fderiv_apply (i : ℕ) {q v : ℂ}
    (hw : DifferentiableAt ℝ (w.weight i) q) (hPositive : 0 < w.weight i q) :
    fderiv ℝ (halfLogWeight w i) q v = fderiv ℝ (w.weight i) q v / (2 * w.weight i q) := by
  let L : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hl := (hw.hasFDerivAt.log hPositive.ne')
  have hL := L.hasFDerivAt.comp q hl
  have hFun : halfLogWeight w i = L ∘ fun x => Real.log (w.weight i x) := by
    funext x
    simp [halfLogWeight, L, div_eq_mul_inv, mul_comm]
  rw [hFun, hL.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.id_apply, L]
  field_simp [hPositive.ne']

/-- Conservation of the original squared speed for the original explicit
conformal geodesic ODE. The same weight and both original acceleration
terms occur in the calculation. -/
theorem hasDerivAt_geodesic_energy_zero (i : ℕ) {z v : ℝ → ℂ} {t : ℝ}
    (hZ : HasDerivAt z (v t) t)
    (hV : HasDerivAt v (geodesicAcceleration w i (z t) (v t)) t)
    (hW : DifferentiableAt ℝ (w.weight i) (z t)) (hPositive : 0 < w.weight i (z t)) :
    HasDerivAt (fun s => w.weight i (z s) * ‖v s‖ ^ 2) 0 t := by
  let q := z t
  let u := v t
  let m := w.weight i q
  let D := fderiv ℝ (w.weight i) q
  let L := fderiv ℝ (halfLogWeight w i) q
  let a := geodesicAcceleration w i q u
  have hCompute : ⟪u, a⟫_ℝ = -(‖u‖ ^ 2 * L u) := by
    change ⟪u, ‖u‖ ^ 2 • localGradient (halfLogWeight w i) q - (2 * L u) • u⟫_ℝ = _
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_localGradient,
      real_inner_self_eq_norm_sq]
    change ‖u‖ ^ 2 * L u - 2 * L u * ‖u‖ ^ 2 = -(‖u‖ ^ 2 * L u)
    ring
  have hHalf : L u = D u / (2 * m) := halfLogWeight_fderiv_apply w i hW hPositive
  have h := (hW.hasFDerivAt.comp_hasDerivAt t hZ).mul hV.norm_sq
  change HasDerivAt (fun s => w.weight i (z s) * ‖v s‖ ^ 2)
    (D u * ‖u‖ ^ 2 + m * (2 * ⟪u, a⟫_ℝ)) t at h
  rw [hCompute, hHalf] at h
  have hm : m ≠ 0 := hPositive.ne'
  convert h using 1
  field_simp [hm] <;> ring

/-- In any original chart along a genuine geodesic, the original coordinate
energy has derivative zero at every time for which the curve is in the
actual chart source. -/
theorem original_geodesic_energy_derivative_zero {γ : ℝ → M} (hγ : IsGeodesicCurve w γ)
    (hSmooth : SmoothWeight M w) (i : ℕ) (t : ℝ) (ht : γ t ∈ (A.chart i).source) :
    let z := (A.chart i) ∘ γ
    let v := fun s => fderiv ℝ z s (1 : ℝ)
    HasDerivAt (fun s => w.weight i (z s) * ‖v s‖ ^ 2) 0 t := by
  intro z v
  have hOpen := (A.chart i).open_source.preimage hγ.1
  have hZ := ((hγ.2 i).1 t ht).contDiffAt (hOpen.mem_nhds ht)
  have hvDiff : ContDiffAt ℝ 1 v t :=
    (hZ.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const
  have hzDiff := hZ.differentiableAt (by simp)
  have hv := (hvDiff.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  change HasDerivAt v (fderiv ℝ (fun s => fderiv ℝ z s (1 : ℝ)) t 1) t at hv
  rw [(hγ.2 i).2 t ht] at hv
  have hzTarget : z t ∈ (A.chart i).target := (A.chart i).map_source ht
  have hW : DifferentiableAt ℝ (w.weight i) (z t) :=
    ((hSmooth i (z t) hzTarget).contDiffAt ((A.chart i).open_target.mem_nhds hzTarget)).differentiableAt
      (by simp)
  exact hasDerivAt_geodesic_energy_zero w i hzDiff.hasFDerivAt.hasDerivAt hv hW
    (w.positive i (z t) hzTarget)

/-- The original coordinate energy is constant on each connected open time
interval which stays in the literal original chart. -/
theorem original_geodesic_energy_eq_on_chart {γ : ℝ → M} (hγ : IsGeodesicCurve w γ)
    (hSmooth : SmoothWeight M w) (i : ℕ) {U : Set ℝ} (hU : IsOpen U) (hConn : IsPreconnected U)
    (hIn : ∀ t ∈ U, γ t ∈ (A.chart i).source) {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) :
    let z := (A.chart i) ∘ γ
    let energy (r : ℝ) := w.weight i (z r) * ‖fderiv ℝ z r (1 : ℝ)‖ ^ 2
    energy s = energy t := by
  intro z energy
  have hD (r : ℝ) (hr : r ∈ U) : HasDerivAt energy 0 r :=
    original_geodesic_energy_derivative_zero w hγ hSmooth i r (hIn r hr)
  exact hU.is_const_of_deriv_eq_zero hConn (fun r hr => (hD r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hD r hr).deriv) hs ht

end WP.V5.Geometry.ConformalNormal.MetricConstruction

import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicHyperbolicSlope
import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient

/-! The paper's weak gradient and the intrinsic slope on a smooth interior
chart, with the hyperbolic height factor in the energy normalization. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set MeasureTheory WP.Analysis.MetricRelaxation
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open scoped ENNReal UpperHalfPlane Topology

private theorem complex_real_differential_apply (D : ℂ →L[ℝ] ℝ) (z : ℂ) :
    D z = z.re * D 1 + z.im * D Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    D z = D (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg D hz
    _ = _ := by simp only [map_add, map_smul, smul_eq_mul]

/-- The squared operator norm uses the sum of the two squared coordinate
derivatives in the Euclidean chart. -/
theorem complex_real_differential_norm_sq (D : ℂ →L[ℝ] ℝ) :
    ‖D‖ ^ 2 = (D 1) ^ 2 + (D Complex.I) ^ 2 := by
  let z : ℂ := ⟨D 1, D Complex.I⟩
  have hzsq : ‖z‖ ^ 2 = (D 1) ^ 2 + (D Complex.I) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    ring
  have hnorm : ‖D‖ ≤ ‖z‖ := by
    apply D.opNorm_le_bound (norm_nonneg z)
    intro w
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.norm_eq_abs, sq_abs, complex_real_differential_apply, hzsq,
      Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (D 1 * w.im - D Complex.I * w.re)]
  have hreverse : ‖z‖ ≤ ‖D‖ := by
    by_cases hz : z = 0
    · simp [hz]
    have hv : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have happly : D z = ‖z‖ ^ 2 := by
      rw [complex_real_differential_apply, hzsq]
      dsimp [z]
      ring
    have hle := D.le_opNorm z
    rw [happly, Real.norm_of_nonneg (sq_nonneg _), pow_two] at hle
    exact le_of_mul_le_mul_right hle hv
  rw [le_antisymm hnorm hreverse, hzsq]

private theorem real_chart_partial_derivatives (F : ℂ → ℝ) {p : Plane}
    {D : ℂ →L[ℝ] ℝ} (hF : HasFDerivAt F D (Complex.equivRealProdCLM.symm p)) :
    fderiv ℝ (fun q : Plane => (F (Complex.equivRealProdCLM.symm q) : ℂ)) p (1, 0) =
        (D 1 : ℂ) ∧
      fderiv ℝ (fun q : Plane => (F (Complex.equivRealProdCLM.symm q) : ℂ)) p (0, 1) =
        (D Complex.I : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp p
    (hF.comp p Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt)
  change HasFDerivAt (fun q : Plane => (F (Complex.equivRealProdCLM.symm q) : ℂ))
    _ p at h
  rw [h.fderiv]
  constructor <;> rfl

/-- On a smooth real chart, the squared metric slope is exactly the
genuine weak hyperbolic energy density almost everywhere. The chart can be taken
inside the original bordered domain, with the quotient metric unchanged. -/
theorem quotient_interior_localSlope_sq_eq_weakGradient
    (S : WP.External.HyperbolicPacking.QuotientSurface)
    (f : S.Point → ℝ) (F : ℂ → ℝ) {Omega : Set Plane} (hOmega : IsOpen Omega)
    (hF : ContDiffOn ℝ 1 F (Complex.equivRealProdCLM ⁻¹' Omega))
    (hinterior : ∀ z : ℍ, (z.re, z.im) ∈ Omega → z ∈ interior S.domain)
    (hchart : ∀ z : ℍ, (z.re, z.im) ∈ Omega → F (z : ℂ) = f (S.project z))
    {gx gy : Plane → ℂ}
    (hweak : WeakGradientOn Omega
      (fun p : Plane => (F (Complex.equivRealProdCLM.symm p) : ℂ)) gx gy) :
    ∀ᵐ z : ℍ ∂volume, (z.re, z.im) ∈ Omega →
      localSlope f (S.project z) ^ 2 = ENNReal.ofReal
        (z.im ^ 2 * (‖gx (z.re, z.im)‖ ^ 2 + ‖gy (z.re, z.im)‖ ^ 2)) := by
  let G : Plane → ℂ := fun p => (F (Complex.equivRealProdCLM.symm p) : ℂ)
  have hG : ContDiffOn ℝ 1 G Omega := by
    apply Complex.ofRealCLM.contDiff.comp_contDiffOn
    apply hF.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn
    intro p hp
    simpa using hp
  obtain ⟨hx, hy⟩ := weakGradientOn_unique hOmega hweak
    (weakGradientOn_of_C1 hOmega G hG)
  have hup := upperHalfPlane_ae_of_plane_ae
    (((ae_restrict_iff' hOmega.measurableSet).mp hx).and
      ((ae_restrict_iff' hOmega.measurableSet).mp hy))
  filter_upwards [hup] with z hz hp
  have hO : IsOpen (Complex.equivRealProdCLM ⁻¹' Omega) :=
    hOmega.preimage Complex.equivRealProdCLM.continuous
  have hp' : (z : ℂ) ∈ Complex.equivRealProdCLM ⁻¹' Omega := hp
  have hFz := ((hF.differentiableOn (by norm_num)).differentiableAt
    (hO.mem_nhds hp')).hasFDerivAt
  have hcoords : Complex.equivRealProdCLM.symm (z.re, z.im) = (z : ℂ) := by
    apply Complex.ext <;> rfl
  obtain ⟨hpx, hpy⟩ :=
    real_chart_partial_derivatives F (p := (z.re, z.im)) (hcoords ▸ hFz)
  have hcontinuous : Continuous (fun y : ℍ => (y.re, y.im)) :=
    Complex.equivRealProdCLM.continuous.comp UpperHalfPlane.continuous_coe
  have hevent : ∀ᶠ y : ℍ in 𝓝 z, F (y : ℂ) = f (S.project y) :=
    ((hcontinuous.tendsto z).eventually (hOmega.mem_nhds hp)).mono hchart
  rw [quotient_interior_localSlope_eq_differential S (hinterior z hp) f hFz hevent,
    ← ENNReal.ofReal_pow (by positivity), mul_pow, complex_real_differential_norm_sq,
    hz.1 hp, hz.2 hp, hpx, hpy]
  simp [hcoords]

end WP.Spectral.RelativeGeodesic

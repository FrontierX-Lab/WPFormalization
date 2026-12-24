import Papers.WP.Proof.Analysis.Cohomology.ProjectiveIntegral

/-! The genuine global integral equals the full finite-chart integral. The
actual O(1) curvature has normalized pairing one and hence nonzero de Rham class.
This is not yet an identification with an integral topological Chern class or
with a DM psi intersection. -/
noncomputable section
namespace WP.Geometry.ProjectiveStokes
open ProjectiveDeRham ProjectiveNodal SmoothForms FubiniStudy MeasureTheory

theorem formDensity_overlap (w : atlasForms 2) (z : ℂ) (hz : z ≠ 0) :
    formDensity w false z = (‖z‖⁻¹ ^ 4 : ℝ) • formDensity w true z⁻¹ := by
  have h := compatible w false true z (by change z ≠ 0; exact hz)
  change (w.val false).val z = ((w.val true).val z⁻¹).compContinuousLinearMap
    (fderiv ℝ (fun x : ℂ => x⁻¹) z) at h
  have he := congrArg (fun a : ℂ [⋀^Fin 2]→L[ℝ] ℂ => a ![1, Complex.I]) h
  rw [ComplexInversion.twoForm_actual_inverse_comp _ z hz] at he
  exact he

theorem density_partition_ae (w : atlasForms 2) :
    (fun z : ℂ => finiteCutoff z • formDensity w false z +
      (‖z‖⁻¹ ^ 4 : ℝ) • (infinityCutoff z⁻¹ • formDensity w true z⁻¹)) =ᵐ[volume]
      formDensity w false := by
  filter_upwards [volume.ae_ne (0 : ℂ)] with z hz
  rw [smul_comm (‖z‖⁻¹ ^ 4) (infinityCutoff z⁻¹), ← formDensity_overlap w z hz,
    ← add_smul, partition_on_overlap z hz, one_smul]

/-- Smoothness at infinity supplies the finite-chart decay needed for actual
integrability; no separate integrability hypothesis is imposed on global forms. -/
theorem formDensity_finite_integrable (w : atlasForms 2) : Integrable (formDensity w false) :=
  ((finiteDensity_integrable w).add
    (ComplexInversion.integrable_inverse _ (infinityDensity_integrable w))).congr
      (density_partition_ae w)

theorem projectiveIntegral_eq_finite_chart (w : atlasForms 2) :
    projectiveIntegral w = ∫ z : ℂ, formDensity w false z := by
  rw [← integral_congr_ae (density_partition_ae w),
    integral_add (finiteDensity_integrable w)
      (ComplexInversion.integrable_inverse _ (infinityDensity_integrable w)),
    ComplexInversion.integral_inverse (fun z : ℂ => infinityCutoff z • formDensity w true z)]
  rfl

/-- Normalization used by the actual dual tautological curvature. -/
def normalizedPairing : ProjectiveH2 →ₗ[ℝ] ℂ :=
  (Complex.I / (2 * Real.pi)) • projectivePairing

theorem normalizedPairing_curvatureClass : normalizedPairing curvatureClass = 1 := by
  change Complex.I / (2 * Real.pi) * projectiveIntegral curvatureAtlas = 1
  rw [projectiveIntegral_eq_finite_chart, ← integral_const_mul]
  change (∫ z : ℂ, Complex.I / (2 * Real.pi) * extDeriv connectionForm z ![1, Complex.I]) = 1
  simp_rw [normalized_curvature_density]
  rw [integral_complex_ofReal, integral_fsDensity, Complex.ofReal_one]

/-- The actual global curvature class is nonzero, proved by the descended
integral. Local primitives do not produce a global primitive. -/
theorem curvatureClass_ne_zero : curvatureClass ≠ 0 := by
  intro h
  have hh := normalizedPairing_curvatureClass
  rw [h, map_zero] at hh
  exact zero_ne_one hh

theorem curvature_has_no_global_primitive :
    ¬∃ a : atlasForms 1, atlasDifferential 1 a = curvatureAtlas := by
  intro h
  exact curvatureClass_ne_zero (curvatureClass_zero_iff_global_primitive.mpr h)

/-- Any actual global exact change of representative preserves the normalized
pairing. This is immediately available to the connection-change construction. -/
theorem normalizedPairing_exact_change (w : atlasForms 2) (a : atlasForms 1) :
    normalizedPairing (twoClass (w + atlasDifferential 1 a)) = normalizedPairing (twoClass w) := by
  have he : twoClass (atlasDifferential 1 a) = 0 :=
    (twoClass_eq_zero_iff _).mpr ⟨a, rfl⟩
  rw [map_add, he, add_zero]

end WP.Geometry.ProjectiveStokes

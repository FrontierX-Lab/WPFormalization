import Papers.WP.Proof.Analysis.Cohomology.CorrectedPartition
import Papers.WP.Proof.Analysis.Cohomology.CompactComplexPrimitive
import Papers.WP.Proof.Analysis.Cohomology.SwapCharts
import Papers.WP.Proof.Analysis.Cohomology.AtlasDetermination

/-! The actual global degree-two integral kernel is exactly the actual image
of the exterior derivative, proved using compact plane primitives and gluing. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open SmoothForms ProjectiveDeRham ProjectiveWedge ProjectiveStokes Set

/-- Every actual smooth global top form of integral zero has a genuine smooth
global one-form primitive. All local primitives used here are proved compact. -/
 theorem integral_zero_exact (w : atlasForms 2) (hw : projectiveIntegral w = 0) :
    ∃ a : atlasForms 1, atlasDifferential 1 a = w := by
  obtain ⟨a0, hc0, ha0⟩ := complex_compact_primitive (correctedFiniteDensity w)
    (correctedFiniteDensity_smooth w) (correctedFiniteDensity_compact w) (correctedFiniteDensity_integral w)
  obtain ⟨a1, hc1, ha1⟩ := complex_compact_primitive (correctedInfinityDensity w)
    (correctedInfinityDensity_smooth w) (correctedInfinityDensity_compact w) (correctedInfinityDensity_integral w hw)
  let a := compactGlobalOne a0 hc0 + swapAtlas 1 (compactGlobalOne a1 hc1)
  refine ⟨a, ?_⟩
  apply atlas_finite_injective 2
  apply Subtype.ext
  apply Continuous.ext_on (dense_compl_singleton (0 : ℂ))
    (smooth ℂ ℂ ((atlasDifferential 1 a).val false)).continuous (smooth ℂ ℂ (w.val false)).continuous
  intro z hz
  apply twoForm_ext_basis
  have hd : atlasDifferential 1 a = atlasDifferential 1 (compactGlobalOne a0 hc0) +
      swapAtlas 2 (atlasDifferential 1 (compactGlobalOne a1 hc1)) := by
    dsimp only [a]
    rw [map_add, swapAtlas_differential]
  rw [hd]
  change (differential ℂ ℂ 1 a0).val z ![1, Complex.I] +
    (differential ℂ ℂ 1 (inverseOneForm a1 hc1)).val z ![1, Complex.I] = _
  rw [ha0, inverseOneForm_differential_basis a1 hc1 z hz, ha1, ← inverseJacobian_norm]
  exact correctedDensity_partition w z hz

 theorem projectiveIntegral_eq_zero_iff (w : atlasForms 2) :
    projectiveIntegral w = 0 ↔ ∃ a : atlasForms 1, atlasDifferential 1 a = w := by
  constructor
  · exact integral_zero_exact w
  · rintro ⟨a, rfl⟩
    exact projective_stokes a

 theorem twoClass_eq_iff_integral (w v : atlasForms 2) :
    twoClass w = twoClass v ↔ projectiveIntegral w = projectiveIntegral v := by
  rw [twoClass_eq_iff, ← projectiveIntegral_eq_zero_iff, map_sub, sub_eq_zero]

/-- In particular, the descended integral is injective on the previously
constructed genuine degree-two quotient, without changing that quotient. -/
 theorem projectivePairing_injective : Function.Injective projectivePairing := by
  intro x y h
  obtain ⟨w, rfl⟩ := exactTwoForms.mkQ_surjective x
  obtain ⟨v, rfl⟩ := exactTwoForms.mkQ_surjective y
  exact (twoClass_eq_iff_integral w v).mpr h

end WP.Geometry.ProjectiveH2Construction

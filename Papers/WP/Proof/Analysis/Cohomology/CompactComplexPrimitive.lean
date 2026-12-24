import Papers.WP.Proof.Analysis.Cohomology.RealPlaneCoordinates
import Papers.WP.Proof.Analysis.Cohomology.CompactPlanePrimitive

/-! Compactly supported actual one-form primitives on the complex coordinate
plane, with its true real orientation and Lebesgue measure. -/
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open SmoothForms MeasureTheory
open scoped ContDiff

 theorem complex_compact_primitive (q : ℂ → ℂ) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hz : (∫ z : ℂ, q z) = 0) :
    ∃ a : smoothForms ℂ ℂ 1, HasCompactSupport a.val ∧
      ∀ z : ℂ, (differential ℂ ℂ 1 a).val z ![1, Complex.I] = q z := by
  let qr : ℝ × ℝ → ℂ := fun p => q (Complex.equivRealProdCLM.symm p)
  have hqr : ContDiff ℝ ∞ qr := hq.comp Complex.equivRealProdCLM.symm.contDiff
  have hcr : HasCompactSupport qr := hc.comp_homeomorph Complex.equivRealProdCLM.symm.toHomeomorph
  have hzr : (∫ p : ℝ × ℝ, qr p) = 0 := (integral_realCoordinates q).trans hz
  obtain ⟨P, Q, hP, hQ, hcP, hcQ, hPQ⟩ :=
    WP.Analysis.CompactPlanePrimitive.exists_compact_primitive qr hqr hcr hzr
  refine ⟨coordinateOneForm P Q hP hQ, coordinateOneForm_compact P Q hP hQ hcP hcQ, ?_⟩
  intro z
  rw [coordinateOneForm_differential, hPQ]
  exact congrArg q (Complex.equivRealProdCLM.symm_apply_apply z)

end WP.Geometry.ProjectiveH2Construction

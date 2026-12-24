import Papers.WP.Proof.Geometry.HyperbolicPeriodicEndpoints
import Papers.WP.Proof.Geometry.HyperbolicMoebiusBoundaryLimits

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Filter

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial
open Classification

/-- Cayley, the proved conjugator normalization, and an arbitrary actual SL
change of frame applied to a concrete continuous lifted curve. -/
def periodicDiskCurve (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (G : C(ℝ, ℍ)) (P : SL(2, ℝ)) : C(ℝ, ℂ) where
  toFun t := cayley (P • normalizedCurve A hA G t)
  continuous_toFun := continuous_cayley.comp
    ((Homeomorph.smul P).continuous.comp
      ((Homeomorph.smul (conjugator A hA)⁻¹).continuous.comp G.continuous))

theorem periodicDiskCurve_norm_lt_one (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (G : C(ℝ, ℍ)) (P : SL(2, ℝ)) (t : ℝ) : ‖periodicDiskCurve A hA G P t‖ < 1 :=
  cayley_norm_lt_one _

theorem periodicDiskCurve_injective (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (G : C(ℝ, ℍ)) (P : SL(2, ℝ)) (hG : Function.Injective G) :
    Function.Injective (periodicDiskCurve A hA G P) := by
  intro s t he
  apply hG
  apply (isometry_smul ℍ (conjugator A hA)⁻¹).injective
  apply (isometry_smul ℍ P).injective
  apply cayleyHomeomorph.injective
  exact Subtype.ext he

/-- The positive end is the genuine endpoint of the same SL-translated
actual geodesic, in the chosen common disk frame. -/
theorem periodicDiskCurve_atTop (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (G : C(ℝ, ℍ)) (P : SL(2, ℝ)) (hG : ∀ t : ℝ, G (t + 1) = A • G t) :
    Tendsto (periodicDiskCurve A hA G P) atTop (𝓝 (axisCurve P 1)) :=
  cayley_smul_tendsto_of_im_atTop P _ (normalizedCurve_im_atTop A hA G hG)

/-- The negative end is the other genuine endpoint in the same disk frame. -/
theorem periodicDiskCurve_atBot (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (G : C(ℝ, ℍ)) (P : SL(2, ℝ)) (hG : ∀ t : ℝ, G (t + 1) = A • G t) :
    Tendsto (periodicDiskCurve A hA G P) atBot (𝓝 (axisCurve P 0)) :=
  cayley_smul_tendsto_of_coe_zero P _ (normalizedCurve_coe_atBot A hA G hG)

/-- The actual lifted curve, expressed directly in any desired frame S,
agrees pointwise with the normalized expression. This permits comparisons of
different original deck endpoints in a single common disk. -/
theorem periodicDiskCurve_change_frame (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (G : C(ℝ, ℍ)) (S : SL(2, ℝ)) (t : ℝ) :
    periodicDiskCurve A hA G (S * conjugator A hA) t = cayley (S • G t) := by
  change cayley ((S * conjugator A hA) • ((conjugator A hA)⁻¹ • G t)) = _
  rw [mul_smul, smul_inv_smul]

end WP.Geometry.HyperbolicBoundary

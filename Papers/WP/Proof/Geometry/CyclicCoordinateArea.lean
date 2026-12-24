import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates
import Papers.WP.Proof.Geometry.CayleyAreaChange
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
open scoped UpperHalfPlane ENNReal
open MeasureTheory Set
namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- The real-coordinate expression of the existing inverse plane chart. -/
def inversePair (p:ℝ×ℝ) : ℝ×ℝ := (p.1*Real.exp p.2,Real.exp p.2)

def inversePairFDeriv (p:ℝ×ℝ) : (ℝ×ℝ)→L[ℝ](ℝ×ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.exp p.2,p.1*Real.exp p.2;0,Real.exp p.2]).toContinuousLinearMap

theorem hasFDerivAt_inversePair (p:ℝ×ℝ) :
    HasFDerivAt inversePair (inversePairFDeriv p) p := by
  unfold inversePairFDeriv
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert HasFDerivAt.prodMk (𝕜:=ℝ)
    (hasFDerivAt_fst.mul ((Real.hasDerivAt_exp p.2).comp_hasFDerivAt p hasFDerivAt_snd))
    ((Real.hasDerivAt_exp p.2).comp_hasFDerivAt p hasFDerivAt_snd) using 2 <;>
    simp [smul_smul,add_comm,inversePair]

theorem det_inversePairFDeriv (p:ℝ×ℝ) :
    (inversePairFDeriv p).det=(Real.exp p.2)^2 := by
  simp [inversePairFDeriv,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,
    Matrix.det_fin_two_of,pow_two]

theorem inversePair_injective : Function.Injective inversePair := by
  intro p q h
  have hy : p.2=q.2 := Real.exp_injective (congrArg Prod.snd h)
  have hx : p.1=q.1 := by
    have h' := congrArg Prod.fst h
    dsimp [inversePair] at h'
    rw [hy] at h'
    exact mul_right_cancel₀ (Real.exp_ne_zero _) h'
  exact Prod.ext hx hy

/-- The existing logarithmic-height chart has exactly unit Poincare area
Jacobian: the genuine Euclidean determinant cancels the genuine y^-2 density. -/
theorem volume_image_planeCoordinates_symm {s:Set (ℝ×ℝ)} (hs:MeasurableSet s) :
    volume (planeCoordinates.symm '' s)=volume s := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have he : UpperHalfPlane.coe '' (planeCoordinates.symm '' s)=
      Complex.measurableEquivRealProd.symm '' (inversePair '' s) := by
    rw [image_image,image_image]
    rfl
  rw [he,←Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun p _ => (hasFDerivAt_inversePair p).hasFDerivWithinAt) inversePair_injective.injOn]
  calc
    _ = ∫⁻ _p in s,(1:ℝ≥0∞) := by
      apply setLIntegral_congr_fun hs
      intro p _
      dsimp only
      rw [WP.Geometry.HyperbolicArea.density_eq_ofReal,det_inversePairFDeriv,
        abs_of_nonneg (sq_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
      change ENNReal.ofReal ((Real.exp p.2)^2*(1/(Real.exp p.2)^2))=1
      simp [Real.exp_ne_zero]
    _ = volume s := by simp

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

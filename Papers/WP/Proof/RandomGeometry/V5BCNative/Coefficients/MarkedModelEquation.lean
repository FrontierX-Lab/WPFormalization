import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MarkedAngleEquation
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.TriangleConvolution

/-! BC (22) for the actual entire Bessel expression on the native type domain.
The pi boundary is used only as an analytic boundary value, never as a native
probability or a conditioned tree law. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis Set MeasureTheory

def angularGermModel (y:ℂ) : ℝ→ℂ :=
  (Ico (0:ℝ) Real.pi).indicator (fun θ:ℝ=>markedEntire θ y)

lemma markedAngle_continuous (y:ℂ) : Continuous (fun θ:ℝ=>markedEntire θ y) :=
  continuous_iff_continuousAt.mpr (fun θ=>(markedAngle_hasDerivAt y θ).continuousAt)

lemma angularGermModel_triangle (θ:ℝ) (y:ℂ) :
    (fun p:AnglePair=>if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
      angularGermModel y p.1*angularGermModel y p.2 else 0)=
      triangleProduct θ (fun θ:ℝ=>markedEntire θ y) := by
  classical
  funext p
  by_cases hs:θ<p.1+p.2 ∧ p.1+p.2<Real.pi
  · rw [ite_eq_left hs]
    unfold triangleProduct
    rw [ite_eq_left hs]
    by_cases ha:p.1 ∈ Icc (0:ℝ) Real.pi
    · by_cases hb:p.2 ∈ Icc (0:ℝ) Real.pi
      · have ha':p.1 ∈ Ico (0:ℝ) Real.pi:=⟨ha.1,by linarith [hb.1,hs.2]⟩
        have hb':p.2 ∈ Ico (0:ℝ) Real.pi:=⟨hb.1,by linarith [ha.1,hs.2]⟩
        simp only [angularGermModel,clippedAngle,Set.indicator_of_mem ha',Set.indicator_of_mem hb',
          Set.indicator_of_mem ha,Set.indicator_of_mem hb]
      · have hb':p.2 ∉ Ico (0:ℝ) Real.pi:=fun h=>hb ⟨h.1,h.2.le⟩
        simp only [angularGermModel,clippedAngle,Set.indicator_of_notMem hb',
          Set.indicator_of_notMem hb,mul_zero]
    · have ha':p.1 ∉ Ico (0:ℝ) Real.pi:=fun h=>ha ⟨h.1,h.2.le⟩
      simp only [angularGermModel,clippedAngle,Set.indicator_of_notMem ha',
        Set.indicator_of_notMem ha,zero_mul]
  · simp only [triangleProduct,ite_eq_right hs]

lemma angularGermModel_density_integrable (θ:ℝ) (y:ℂ) :
    Integrable (fun p:AnglePair=>if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
      angularGermModel y p.1*angularGermModel y p.2 else 0) := by
  rw [angularGermModel_triangle]
  exact triangleProduct_integrable θ _ (markedAngle_continuous y)

lemma actual_bessel_tree_equation (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) (y:ℂ) :
    angularGermModel y θ=scaledInverseMap y+
      ∫ p:AnglePair,if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
        angularGermModel y p.1*angularGermModel y p.2 else 0 := by
  rw [angularGermModel_triangle,
    triangle_convolution_integral θ ⟨hθ.1,hθ.2.le⟩ _ (markedAngle_continuous y)]
  rw [angularGermModel,Set.indicator_of_mem hθ]
  exact actual_marked_angle_integral_equation y θ ⟨hθ.1,hθ.2.le⟩

end WP.V5.Brownian.BC.CoefficientRoot

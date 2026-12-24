import Papers.WP.Proof.Local.ParabolicMean.Arithmetic
import Papers.WP.Proof.Local.AnnularFibreBounds.Window
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes
import Papers.WP.Proof.Volumes.ClosedVolumePositivity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe v w
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.ParabolicMean
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Stage1.CyclicModels WP.V5.Stage1.AnnularBound
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

/-- Existing true volume positivity supplies ALL stable types, including
n=0; no additional WP-positive-mass field or exclusion is introduced. -/
theorem source_wp_probability (g n : ℕ) (hs : WP.Stable g n) :
    IsProbabilityMeasure (wpProbability G g n) := by
  by_cases hn : n=0
  · subst n
    have hg : 2≤g := by unfold WP.Stable at hs;omega
    have hv : 0<cuspVolume G g 0 := by
      rw [WP.Geometry.cuspVolume_eq_volumeModel P G g 0 hs]
      exact WP.V5.Stage1.ShortTight.volumeModel_closed_pos P g hg
    apply wpProbability_isProbabilityMeasure G g 0 hs
    intro hz
    simp [cuspVolume,wpVolume,hz] at hv
  · exact WP.V5.CoefficientsVolume.actual_wp_probability P G g n hs (by omega)

/-- The literal original W.6 parabolic summand, divided by the SAME physical
source area, integrated under the original normalized WP measure. This
arithmetic identity is consumed by W.6 only at positive order; it is not a
geometric order-zero expansion or a replacement expected-factorial statistic. -/
theorem actual_wp_parabolic_integral (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (R : ℝ) (j : ℕ) (f : WindowTuple R j → ℝ) :
    (∫ X : G.Moduli g n (fun _ => 0),
      ((area (B.group g n hs X) univ).toReal)⁻¹ * ((n:ℝ)*parabolicWindowFibre R j f)
      ∂wpProbability G g n)=cuspCoefficient g n*parabolicWindowFibre R j f := by
  let _ := source_wp_probability (G:=G) g n hs
  have hA (X : G.Moduli g n (fun _ => 0)) :
      (area (B.group g n hs X) univ).toReal=physicalArea g n := by
    rw [B.actualArea]
    exact ENNReal.toReal_ofReal (physicalArea_pos g n hs).le
  simp_rw [hA]
  rw [integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
  unfold cuspCoefficient
  ring

/-- ONE K_R before EVERY positive j and every original unit-bounded Borel
test. Orders above two use the genuine source vanishing, not a product count. -/
theorem uniform_positive_parabolic_bound (R : ℝ) :
    ∃ K : ℝ,0<K ∧ ∀ j : ℕ,0<j → ∀ f : WindowTuple R j → ℝ,
      Measurable f → (∀ a,|f a|≤1) → |parabolicWindowFibre R j f|≤K := by
  obtain ⟨K,hK,hBounds⟩ := uniform_small_order_window_fibres R
  refine ⟨K,hK,?_⟩
  intro j hj f hf hbound
  by_cases hsmall : j≤2
  · have hc : j=1∨j=2 := by omega
    simpa only [max_eq_left (by norm_num : (0:ℝ)≤1),mul_one] using (hBounds 1 (by norm_num) j hc f hf 1 hbound).1
  · have hz := (window_fibres_vanish_above_two 1 (by norm_num) R j (by omega) f).1
    rw [hz,abs_zero]
    exact hK.le

end WP.V5.Local.ParabolicMean

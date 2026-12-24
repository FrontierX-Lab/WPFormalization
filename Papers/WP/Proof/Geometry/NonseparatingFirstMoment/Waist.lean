import Papers.WP.Proof.Geometry.NonseparatingFirstMoment.Limit
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.WaistTest

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.NonseparatingMean
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- Source appN 404–410, nonseparating term: the original full repetition
weight restricted to the CLOSED physical interval [d,T] is o(g) in absolute
first mean. Every cusp sequence is allowed, hence also positive density. -/
theorem truncated_waist_absolute_first_mean_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0< d) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        |curveSum T X Tmax ((Icc d Tmax).indicator (simpleWaistWeight W))|
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop (𝓝 0) := by
  by_cases hT : 0≤Tmax
  · obtain ⟨hf,C,_hC,hbound⟩ :=
      WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    exact weighted_absolute_first_mean_zero T MI gs ns hg Tmax hT _ hf C hbound
  · have he : Icc d Tmax=∅ := Icc_eq_empty_of_lt ((lt_of_not_ge hT).trans hd)
    simp only [he,Set.indicator_empty,curveSum,Finset.sum_const_zero,abs_zero,integral_zero,zero_div]
    exact tendsto_const_nhds

include MI in
/-- The corresponding signed mean. No all-simple or second-moment
conclusion is included; the two-positive-genus term is a separate step. -/
theorem truncated_waist_first_mean_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0< d) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        curveSum T X Tmax ((Icc d Tmax).indicator (simpleWaistWeight W))
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (Eventually.of_forall fun j => ?_)
    (truncated_waist_absolute_first_mean_zero T MI gs ns hg W hsmooth hsupport heven d Tmax hd)
  rw [Real.norm_eq_abs,abs_div]
  have hden : |(gs j : ℝ)|=(gs j : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [hden]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (Nat.cast_nonneg _)

end WP.V5.Stage1.NonseparatingMean

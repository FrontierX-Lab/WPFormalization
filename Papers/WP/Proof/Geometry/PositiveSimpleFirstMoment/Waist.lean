import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Assembly

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SimpleFirstMean
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include T MI in
/-- Source appN404–410: the original CLOSED [d,T] complete simple
orbital repetition statistic has the stated first mean. This includes ALL
simple primitive curves, not only the planar term. Every finite initial
prefix is allowed; genus/stability is needed only eventually. -/
theorem all_simple_truncated_waist_first_mean (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0< lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0< d) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        simpleSum H X Tmax ((Icc d Tmax).indicator (simpleWaistWeight W))
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop
      (𝓝 (lam/((2*Real.pi^2)*XR (densityY lam))*
        ∫t in Icc d Tmax,simpleWaistWeight W t*t*boundaryFactor (densityY lam) t*
          (planarCapSeries P G t (XR (densityY lam))).re)) := by
  by_cases hT : 0≤ Tmax
  · obtain ⟨hf,C,_hC,hbound⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    have ht := all_simple_weighted_first_mean H T MI gs ns hg lam hlam hdensity
      Tmax hT _ hf C hbound
    have he : (∫t in Icc 0 Tmax,(Icc d Tmax).indicator (simpleWaistWeight W) t*t*
        positivePlanarDensity P G lam t)=
        lam/((2*Real.pi^2)*XR (densityY lam))*
          ∫t in Icc d Tmax,simpleWaistWeight W t*t*boundaryFactor (densityY lam) t*
            (planarCapSeries P G t (XR (densityY lam))).re := by
      have hind : (fun t => (Icc d Tmax).indicator (simpleWaistWeight W) t*t*
          positivePlanarDensity P G lam t)=
          (Icc d Tmax).indicator (fun t => simpleWaistWeight W t*t*positivePlanarDensity P G lam t) := by
        funext t
        by_cases ht : t∈Icc d Tmax <;> simp [Set.indicator,ht]
      rw [hind,setIntegral_indicator measurableSet_Icc]
      have hset : Icc (0 : ℝ) Tmax∩Icc d Tmax=Icc d Tmax :=
        inter_eq_right.mpr (fun _ ht => ⟨hd.le.trans ht.1,ht.2⟩)
      rw [hset,←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by unfold positivePlanarDensity;ring
    simpa only [he] using ht
  · have hdt : Tmax< d := (lt_of_not_ge hT).trans hd
    have hempty : Icc d Tmax=∅ := Icc_eq_empty_of_lt hdt
    simp only [hempty,Set.indicator_empty,simpleSum,Finset.sum_const_zero,integral_zero,
      zero_div,Measure.restrict_empty,integral_zero_measure,mul_zero]
    exact tendsto_const_nhds

end WP.V5.Stage1.SimpleFirstMean

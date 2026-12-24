import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Moment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v w z
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar

lemma truncated_density_integral (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (W : ℝ→ℝ) (d Tmax : ℝ) (hd : 0<d) :
    (∫t in Icc 0 Tmax,(Icc d Tmax).indicator (simpleWaistWeight W) t*t*positivePlanarDensity P G lam t)=
      lam/((2*Real.pi^2)*XR (densityY lam))*
        ∫t in Icc d Tmax,simpleWaistWeight W t*t*boundaryFactor (densityY lam) t*
          (planarCapSeries P G t (XR (densityY lam))).re := by
  have hind : (fun t => (Icc d Tmax).indicator (simpleWaistWeight W) t*t*positivePlanarDensity P G lam t)=
      (Icc d Tmax).indicator (fun t => simpleWaistWeight W t*t*positivePlanarDensity P G lam t) := by
    funext t
    by_cases ht : t∈Icc d Tmax <;> simp [Set.indicator,ht]
  rw [hind,setIntegral_indicator measurableSet_Icc]
  have hset : Icc (0 : ℝ) Tmax∩Icc d Tmax=Icc d Tmax :=
    inter_eq_right.mpr (fun _ ht => ⟨hd.le.trans ht.1,ht.2⟩)
  rw [hset,←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by unfold positivePlanarDensity;ring

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- SOURCE appN416–418, the actual two-planar-cap LEADING second moment.
The ORIGINAL full J_W repetition weights are kept in both ORDERED edge
slots on CLOSED[d,T]. The exact coefficient is (lambda/(P*x))^2, with
both physical Jacobians and no extra division by two. -/
theorem truncated_leading_second_moment (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (_heven : ∀x : ℝ,W (-x)=W x) (d Tmax : ℝ) (hd : 0<d) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        weightedSum H T X Tmax (fun R =>
          (Icc d Tmax).indicator (simpleWaistWeight W) (R 0)*
            (Icc d Tmax).indicator (simpleWaistWeight W) (R 1))
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop
      (𝓝 ((lam/((2*Real.pi^2)*XR (densityY lam))*
        ∫t in Icc d Tmax,simpleWaistWeight W t*t*boundaryFactor (densityY lam) t*
          (planarCapSeries P G t (XR (densityY lam))).re)^2)) := by
  by_cases hT : 0≤Tmax
  · obtain ⟨hf,C,_hC,hbound⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test W hsmooth hsupport d Tmax hd
    have ht := leading_product_moment_limit H T MI gs ns hg lam hlam hdensity Tmax hT
      (fun _ => (Icc d Tmax).indicator (simpleWaistWeight W)) (fun _ => hf) (fun _ => C) (fun _ => hbound)
    rw [truncated_density_integral P G lam W d Tmax hd] at ht
    simpa only [pow_two] using ht
  · have he : Icc d Tmax=∅ := Icc_eq_empty_of_lt ((lt_of_not_ge hT).trans hd)
    simp only [he,Set.indicator_empty,mul_zero,weightedSum,WP.V5.Stage1.SimplePairs.selectedSum,
      ite_self,Finset.sum_const_zero,integral_zero,zero_div,Measure.restrict_empty,integral_zero_measure,pow_two]
    exact tendsto_const_nhds

end WP.V5.Stage1.TwoPlanarCaps

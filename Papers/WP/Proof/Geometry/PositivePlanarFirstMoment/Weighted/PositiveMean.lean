import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.PositiveIntegral
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.RealCatalog

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.PositivePlanar.Weighted
open Set Filter MeasureTheory WP.External WP.RandomGeometry

lemma oneBoundaryEnd_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g m : ℕ) (hs : Stable g (m+1)) (t : ℝ) (ht : 0≤t) :
    0≤oneBoundaryEnd P g m t := by
  rw [oneBoundaryEnd_eq_wpVolume P G g m hs t ht]
  exact ENNReal.toReal_nonneg

lemma physical_product_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n k : ℕ) (hg : 2≤g) (hk : 2≤k) (t : ℝ) (ht : 0≤t) :
    0≤oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t := by
  exact mul_nonneg (mul_nonneg
    (oneBoundaryEnd_nonneg P G g (n-k) (by unfold Stable;omega) t ht)
    (oneBoundaryEnd_nonneg P G 0 k (by unfold Stable;omega) t ht)) ht

lemma physical_product_continuous (P : PsiTheory) (g n k : ℕ) :
    Continuous (fun t => oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t) := by
  unfold oneBoundaryEnd boundaryVolumeModel
  fun_prop

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include T MI in
/-- Nonnegative real Borel tests are transported on the actual catalog.
No extra expectation or coefficient hypothesis occurs in this statement. -/
theorem typeSum_nonnegative_mean (hg : 2≤g) (k : ℕ) (hk : 2≤k) (hkn : k≤n)
    (L : ℝ) (f : ℝ→ℝ) (hf : Measurable f) (hnonneg : ∀t,0≤f t) :
    (∫X : G.Moduli g n (fun _ => 0),typeSum H X k L f ∂wpProbability G g n)=
      (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))*
        ∫t in Icc 0 L,f t*(oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t) := by
  have hENN := typeSum_lintegral H T MI hg k hk hkn L
    (fun t => ENNReal.ofReal (f t)) (ENNReal.measurable_ofReal.comp hf)
  have ht := congrArg ENNReal.toReal hENN
  have hleft :
      (∫X : G.Moduli g n (fun _ => 0),typeSum H X k L f ∂wpProbability G g n)=
      (∫⁻X : G.Moduli g n (fun _ => 0),typeSum H X k L (fun t => ENNReal.ofReal (f t))
        ∂wpProbability G g n).toReal := by
    calc
      _ = ∫X : G.Moduli g n (fun _ => 0),
          (typeSum H X k L (fun t => ENNReal.ofReal (f t))).toReal ∂wpProbability G g n := by
        apply integral_congr_ae
        exact Eventually.of_forall fun X => (typeSum_ofReal_toReal H X k L f hnonneg).symm
      _ = _ := by
        simpa only [Function.comp_def] using integral_toReal (μ:=wpProbability G g n)
          (typeSum_measurable H T MI (g:=g) (n:=n) (by omega) k L _
            (ENNReal.measurable_ofReal.comp hf)).aemeasurable
          (Eventually.of_forall fun X => lt_top_iff_ne_top.mpr (typeSum_ofReal_ne_top H X k L f))
  rw [←hleft] at ht
  have hp : 0≤ᵐ[volume.restrict (Icc 0 L)]
      (fun t => f t*(oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (hnonneg t) (physical_product_nonneg P G g n k hg hk t ht.1)
  have hms : AEStronglyMeasurable
      (fun t => f t*(oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t))
      (volume.restrict (Icc 0 L)) :=
    hf.aestronglyMeasurable.mul (physical_product_continuous P g n k).aestronglyMeasurable
  have hi : (∫⁻t in Icc 0 L,ENNReal.ofReal (f t)*
      ENNReal.ofReal (oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t)).toReal=
      ∫t in Icc 0 L,f t*(oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t) := by
    simp_rw [←ENNReal.ofReal_mul (hnonneg _)]
    exact (integral_eq_lintegral_of_nonneg_ae hp hms).symm
  have hmass : (G.wpMeasure g n (fun _ => 0) univ).toReal=volumeModel P g n :=
    WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable;omega)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,hi,hmass] at ht
  rw [generalPlanarStarOrbit_card_real T g n 1 (fun _ => k) hg (fun _ => hk)] at ht
  simp only [Fin.sum_univ_one,Fin.prod_univ_one] at ht
  exact ht.trans (by ring)

end WP.V5.Stage1.PositivePlanar.Weighted

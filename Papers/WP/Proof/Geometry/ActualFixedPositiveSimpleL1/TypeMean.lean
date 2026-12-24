import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.StarLaw
import Papers.WP.Proof.Geometry.ActualCuspDominatedSimpleMean.FirstMean
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.TypeMean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators ENNReal Topology
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix WP.V5.DenseSimple

lemma positive_physical_product (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n k : ℕ) (hg : 1≤g) (hk : 2≤k) (t : ℝ) (ht : 0≤t) :
    0≤oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t := by
  exact mul_nonneg (mul_nonneg
    (oneBoundaryEnd_nonneg P G g (n-k) (by unfold WP.Stable;omega) t ht)
    (oneBoundaryEnd_nonneg P G 0 k (by unfold WP.Stable;omega) t ht)) ht

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include T MI in
theorem type_lintegral (hg : 1≤g) (hn3 : 3≤n) (k : ℕ) (hk : 2≤k) (hkn : k<n)
    (L : ℝ) (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻X : G.Moduli g n (fun _=>0),typeSum H X k L f ∂wpProbability G g n)=
      (G.wpMeasure g n (fun _=>0) univ)⁻¹*
        (Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _=>k)) : ℝ≥0∞)*
          ∫⁻t in Icc 0 L,f t*ENNReal.ofReal (oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t) := by
  simp_rw [typeSum_eq_star H T hg]
  rw [star_probability_lintegral T MI hg hn3
    (by simpa only [Fin.sum_univ_one] using hkn) (fun _=>hk)
    _ (lengthTest_measurable L f hf),orthant_integral_scalar]

include T MI in
theorem type_nonnegative_mean (hg : 1≤g) (hn3 : 3≤n) (k : ℕ) (hk : 2≤k) (hkn : k<n)
    (L : ℝ) (f : ℝ→ℝ) (hf : Measurable f) (hnonneg : ∀t,0≤f t) :
    (∫X : G.Moduli g n (fun _ => 0),typeSum H X k L f ∂wpProbability G g n)=
      (n.descFactorial k : ℝ)/(volumeModel P g n*(k.factorial : ℝ))*
        ∫t in Icc 0 L,f t*(oneBoundaryEnd P g (n-k) t*oneBoundaryEnd P 0 k t*t) := by
  have hENN := type_lintegral H T MI hg hn3 k hk hkn L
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
    exact mul_nonneg (hnonneg t) (positive_physical_product P G g n k hg hk t ht.1)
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
  rw [star_card_real T hg (by simpa only [Fin.sum_univ_one] using hkn) (fun _=>hk)] at ht
  simp only [Fin.sum_univ_one,Fin.prod_univ_one] at ht
  exact ht.trans (by ring)


end WP.V5.PositiveFixedSimple

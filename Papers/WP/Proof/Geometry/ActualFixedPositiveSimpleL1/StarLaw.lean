import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.StarGeometry
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.PositiveMI

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators ENNReal
universe u v w z
namespace WP.V5.PositiveFixedSimple
open WP.External WP.RandomGeometry MeasureTheory
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n r : ℕ} {k : Fin r→ℕ}

include MI in
/-- The original star-orbit integration law at every positive genus, using
n>=3 and a remaining original cusp to supply all stability/exclusion gates. -/
theorem star_probability_lintegral (hg : 1≤g) (hn3 : 3≤n) (hn : (∑i,k i)<n)
    (hk : ∀i,2≤k i) (F : (Fin r→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻X,generalPlanarStarWindowSum T g n r k F X ∂wpProbability G g n)=
      (G.wpMeasure g n (fun _=>0) Set.univ)⁻¹ *
        (Fintype.card (GeneralPlanarStarOrbit T g n r k) : ℝ≥0∞) *
          generalPlanarStarOrthantIntegral P g n r k F := by
  rw [wpProbability,lintegral_smul_measure]
  have he : (∫⁻X,generalPlanarStarWindowSum T g n r k F X ∂G.wpMeasure g n (fun _=>0))=
      (Fintype.card (GeneralPlanarStarOrbit T g n r k) : ℝ≥0∞)*
        generalPlanarStarOrthantIntegral P g n r k F := by
    unfold generalPlanarStarWindowSum
    have hsum := lintegral_tsum (μ:=G.wpMeasure g n (fun _=>0))
      (fun o : GeneralPlanarStarOrbit T g n r k => (MI.orbitSum_measurable o.val F hF).aemeasurable)
    refine hsum.trans ?_
    have ht : ∀o : GeneralPlanarStarOrbit T g n r k,
        (∫⁻X,T.orbitSum o.val F X ∂G.wpMeasure g n (fun _=>0))=
          generalPlanarStarOrthantIntegral P g n r k F := by
      intro o
      rw [MI.orbit_integral o.val (by unfold WP.Stable;omega)
        (by intro h;have h' := congrArg Prod.snd h;omega)
        (by intro h;have h' := congrArg Prod.snd h;omega) F hF,
        star_coefficient T hg o,one_mul]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (pants_orthant_measurable r)] with x hx
      rw [←star_volume_product (G:=G) hg hn hk (generalPlanarOrbitLabel T o) x hx]
      exact congrArg (fun a : ℝ => F x * ENNReal.ofReal a * ∏i, ENNReal.ofReal (x i))
        ((generalPlanarOrbitLabelIso T o).volumeProduct_eq G x hx
          (star_stable g n r k _ hg hn hk)).symm
    simp_rw [ht]
    rw [tsum_fintype]
    simp
  rw [he]
  simp only [smul_eq_mul,mul_assoc]

include G in
theorem two_star_orthant_ofReal {k : Fin 2→ℕ}
    (hg : 1≤g) (hn : (∑i,k i)<n) (hk : ∀i,2≤k i)
    (L : ℝ) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (hF0 : ∀R,0≤F R) (C : ℝ)
    (hbound : ∀R∈Set.Icc (0 : Fin 2→ℝ) (fun _=>L),|F R|≤C) :
    generalPlanarStarOrthantIntegral P g n 2 k
      (WP.V5.Stage1.SimplePairs.pairLengthTest L (fun R=>ENNReal.ofReal (F R)))=
      ENNReal.ofReal (∫R in Set.Icc (0 : Fin 2→ℝ) (fun _=>L),
        F R*(generalPlanarStarVolumeIntegrand P g n 2 k R*(R 0*R 1))) := by
  have he : (fun R => WP.V5.Stage1.SimplePairs.pairLengthTest L (fun R=>ENNReal.ofReal (F R)) R*
      ENNReal.ofReal (generalPlanarStarVolumeIntegrand P g n 2 k R)*∏i,ENNReal.ofReal (R i))=
      fun R => (if ∀i,R i≤L then (1 : ℝ≥0∞) else 0)*
        (ENNReal.ofReal (F R)*ENNReal.ofReal (generalPlanarStarVolumeIntegrand P g n 2 k R)*
          ∏i,ENNReal.ofReal (R i)) := by
    funext R
    by_cases hR : ∀i,R i≤L <;> simp [WP.V5.Stage1.SimplePairs.pairLengthTest,hR]
  have hi : IntegrableOn (fun R => F R*(generalPlanarStarVolumeIntegrand P g n 2 k R*(R 0*R 1)))
      (Set.Icc (0 : Fin 2→ℝ) (fun _=>L)) := by
    have hc : Continuous (fun R : Fin 2→ℝ => generalPlanarStarVolumeIntegrand P g n 2 k R*(R 0*R 1)) :=
      (generalPlanarStarVolumeIntegrand_continuous P g n 2 k).mul (by fun_prop)
    apply Integrable.mono' ((hc.integrableOn_Icc (μ:=volume) (a:=0) (b:=fun _=>L)).norm.const_mul C)
      (hF.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    change ‖F R*(generalPlanarStarVolumeIntegrand P g n 2 k R*(R 0*R 1))‖ ≤
      C*‖generalPlanarStarVolumeIntegrand P g n 2 k R*(R 0*R 1)‖
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound R hR) (norm_nonneg (generalPlanarStarVolumeIntegrand P g n 2 k R*(R 0*R 1)))
  have hp : 0≤ᵐ[volume.restrict (Set.Icc (0 : Fin 2→ℝ) (fun _=>L))]
      (fun R => F R*(generalPlanarStarVolumeIntegrand P g n 2 k R*(R 0*R 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    exact mul_nonneg (hF0 R) (mul_nonneg (star_integrand_nonnegative (G:=G) hg hn hk R hR.1)
      (mul_nonneg (hR.1 0) (hR.1 1)))
  unfold generalPlanarStarOrthantIntegral
  rw [he,pants_lintegral_orthant_upper,pantsBoxMeasure_eq_restrict,
    ofReal_integral_eq_lintegral_ofReal hi hp]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
  rw [ENNReal.ofReal_mul (hF0 R),ENNReal.ofReal_mul
    (star_integrand_nonnegative (G:=G) hg hn hk R hR.1),
    ENNReal.ofReal_mul (hR.1 0),Fin.prod_univ_two]
  exact mul_assoc _ _ _

end WP.V5.PositiveFixedSimple

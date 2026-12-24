import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Bijection
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Integrals

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs

lemma physical_test_integrable (P : PsiTheory) (g n : ℕ) (k : CapType n) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    IntegrableOn (fun R => F R*(generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R*(R 0*R 1)))
      (Icc (0 : Fin 2→ℝ) (fun _ => L)) := by
  have hc : Continuous (fun R : Fin 2→ℝ => generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R*(R 0*R 1)) :=
    (generalPlanarStarVolumeIntegrand_continuous P g n 2 (capCounts k)).mul (by fun_prop)
  apply Integrable.mono' (hc.integrableOn_Icc.norm.const_mul C) (hF.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
  change ‖F R*(generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R*(R 0*R 1))‖≤
    C*‖generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R*(R 0*R 1)‖
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbound R hR) (norm_nonneg _)

lemma physical_test_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hg : 2≤g) (k : CapType n) (L : ℝ) (F : (Fin 2→ℝ)→ℝ) (hF0 : ∀R,0≤F R) :
    0≤ᵐ[volume.restrict (Icc (0 : Fin 2→ℝ) (fun _ => L))]
      (fun R => F R*(generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R*(R 0*R 1))) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
  exact mul_nonneg (hF0 R) (mul_nonneg (generalPlanarStarVolumeIntegrand_nonneg G (capCounts k) hg
    (capCounts_stable k) R hR.1) (mul_nonneg (hR.1 0) (hR.1 1)))

lemma orthant_ofReal (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hg : 2≤g) (k : CapType n) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (hF0 : ∀R,0≤F R) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    generalPlanarStarOrthantIntegral P g n 2 (capCounts k) (pairLengthTest L (fun R => ENNReal.ofReal (F R)))=
      ENNReal.ofReal (∫R in Icc (0 : Fin 2→ℝ) (fun _ => L),
        F R*(generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R*(R 0*R 1))) := by
  have he : (fun R => pairLengthTest L (fun R => ENNReal.ofReal (F R)) R*
      ENNReal.ofReal (generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R)*∏i,ENNReal.ofReal (R i))=
      fun R => (if ∀i,R i≤L then (1 : ℝ≥0∞) else 0)*
        (ENNReal.ofReal (F R)*ENNReal.ofReal (generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R)*∏i,ENNReal.ofReal (R i)) := by
    funext R
    by_cases hR : ∀i,R i≤L <;> simp [pairLengthTest,hR]
  unfold generalPlanarStarOrthantIntegral
  rw [he,pants_lintegral_orthant_upper,pantsBoxMeasure_eq_restrict,
    ofReal_integral_eq_lintegral_ofReal (physical_test_integrable P g n k L F hF C hbound)
      (physical_test_nonneg P G g n hg k L F hF0)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
  rw [ENNReal.ofReal_mul (hF0 R),ENNReal.ofReal_mul
    (generalPlanarStarVolumeIntegrand_nonneg G (capCounts k) hg (capCounts_stable k) R hR.1),
    ENNReal.ofReal_mul (hR.1 0),Fin.prod_univ_two]
  exact mul_assoc _ _ _

lemma capType_density (P : PsiTheory) (g n : ℕ) (R : Fin 2→ℝ) :
    (∑k : CapType n,((n.descFactorial (∑i,capCounts k i) : ℝ)/
      (volumeModel P g n*∏i,((capCounts k i).factorial : ℝ)))*
        generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R)=cutDensity P g n R := by
  simp_rw [physical_star_prefactor]
  exact capType_sum n (fun k l => physicalTerm P g n k l R)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include MI in
lemma typed_lintegral_ofReal (hg : 3≤g) (hn : 1≤n) (k : CapType n) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (hF0 : ∀R,0≤F R) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    (∫⁻X : G.Moduli g n (fun _ => 0),
      generalPlanarStarWindowSum T g n 2 (capCounts k) (pairLengthTest L (fun R => ENNReal.ofReal (F R))) X
        ∂wpProbability G g n)=
      ENNReal.ofReal (((n.descFactorial (∑i,capCounts k i) : ℝ)/
        (volumeModel P g n*∏i,((capCounts k i).factorial : ℝ)))*
          ∫R in Icc (0 : Fin 2→ℝ) (fun _ => L),
            F R*(generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R*(R 0*R 1))) := by
  have hs : Stable g n := by unfold Stable;omega
  have hV : 0<volumeModel P g n := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs hn
  have hmass : G.wpMeasure g n (fun _ => 0) univ=ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))).symm
  rw [generalPlanarStar_probability_lintegral T MI (g:=g) (n:=n) (r:=2) (k:=capCounts k)
    (by omega) (capCounts_stable k) (by intro he;cases Prod.mk.inj he;omega)
    (pairLengthTest L (fun R => ENNReal.ofReal (F R)))
    (pairLengthTest_measurable L (fun R => ENNReal.ofReal (F R)) (ENNReal.measurable_ofReal.comp hF)),
    orthant_ofReal P G g n (by omega) k L F hF hF0 C hbound,hmass,←ENNReal.ofReal_inv_of_pos hV]
  have hc : (Fintype.card (GeneralPlanarStarOrbit T g n 2 (capCounts k)) : ℝ≥0∞)=
      ENNReal.ofReal ((n.descFactorial (∑i,capCounts k i) : ℝ)/(∏i,((capCounts k i).factorial : ℝ))) := by
    rw [←generalPlanarStarOrbit_card_real T g n 2 (capCounts k) (by omega) (capCounts_stable k)]
    exact (ENNReal.ofReal_natCast _).symm
  rw [hc,←ENNReal.ofReal_mul (inv_nonneg.mpr hV.le),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

include MI in
/-- Actual ALL-cap nonnegative pair mean, with every original physical
boundary and label factor kept; no leading-moment assumption is used. -/
theorem leading_lintegral_ofReal (hg : 3≤g) (hn : 1≤n) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F) (hF0 : ∀R,0≤F R) (C : ℝ)
    (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) :
    (∫⁻X : G.Moduli g n (fun _ => 0),weightedSum H T X L (fun R => ENNReal.ofReal (F R)) ∂wpProbability G g n)=
      ENNReal.ofReal (∫R in Icc (0 : Fin 2→ℝ) (fun _ => L),F R*cutDensity P g n R*(R 0*R 1)) := by
  have hV : 0≤volumeModel P g n := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable;omega)]
    exact ENNReal.toReal_nonneg
  simp_rw [weightedSum_eq_stars H T (g:=g) (n:=n) (by omega)]
  have hm (k : CapType n) : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      generalPlanarStarWindowSum T g n 2 (capCounts k) (pairLengthTest L (fun R => ENNReal.ofReal (F R))) X) := by
    unfold generalPlanarStarWindowSum
    exact Measurable.tsum fun o => MI.orbitSum_measurable o.val _
      (pairLengthTest_measurable L (fun R => ENNReal.ofReal (F R)) (ENNReal.measurable_ofReal.comp hF))
  rw [lintegral_finsetSum _ (fun k _ => hm k)]
  simp_rw [typed_lintegral_ofReal H T MI hg hn _ L F hF hF0 C hbound]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (by positivity)
    (integral_nonneg_of_ae (physical_test_nonneg P G g n (by omega) k L F hF0)))]
  congr 1
  simp_rw [←integral_const_mul]
  rw [←integral_finsetSum]
  · apply integral_congr_ae
    exact Eventually.of_forall fun R => by
      dsimp only
      rw [←capType_density P g n R,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
  · intro k _
    exact (physical_test_integrable P g n k L F hF C hbound).const_mul _

end WP.V5.Stage1.TwoPlanarCaps

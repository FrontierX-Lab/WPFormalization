import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.StarLaw
import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.PairUniform
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.StarMean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Topology ENNReal
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.TwoPlanarCaps
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.RegularizedHeat.CuspDensePrefix WP.V5.DenseSimple
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include MI in
lemma typed_star_lintegral (hg : 1≤g) (hn : 3≤n) (k : CapType n) (hkn : (∑i,capCounts k i)<n) (L : ℝ)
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
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs (by omega)
  have hmass : G.wpMeasure g n (fun _ => 0) univ=ENNReal.ofReal (volumeModel P g n) := by
    rw [←WP.Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (fun _ => le_rfl))).symm
  rw [star_probability_lintegral T MI (g:=g) (n:=n) (r:=2) (k:=capCounts k)
    hg hn hkn (capCounts_stable k)
    (pairLengthTest L (fun R => ENNReal.ofReal (F R)))
    (pairLengthTest_measurable L (fun R => ENNReal.ofReal (F R)) (ENNReal.measurable_ofReal.comp hF)),
    two_star_orthant_ofReal (G:=G) hg hkn (capCounts_stable k) L F hF hF0 C hbound,hmass,←ENNReal.ofReal_inv_of_pos hV]
  have hc : (Fintype.card (GeneralPlanarStarOrbit T g n 2 (capCounts k)) : ℝ≥0∞)=
      ENNReal.ofReal ((n.descFactorial (∑i,capCounts k i) : ℝ)/(∏i,((capCounts k i).factorial : ℝ))) := by
    rw [←star_card_real T hg hkn (capCounts_stable k)]
    exact (ENNReal.ofReal_natCast _).symm
  rw [hc,←ENNReal.ofReal_mul (inv_nonneg.mpr hV.le),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring


include MI in
theorem actual_typed_star_integral_positive {g n : ℕ} (hg : 1≤g) (hn : 3≤n)
    (k : CapType n) (hkn : (∑i,capCounts k i)<n) (L : ℝ) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F)
    (hF0 : ∀ R, 0 ≤ F R) (C : ℝ)
    (hbound : ∀ R ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F R| ≤ C) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      (generalPlanarStarWindowSum T g n 2 (capCounts k)
        (pairLengthTest L (fun R => ENNReal.ofReal (F R))) X).toReal)
      (wpProbability G g n) ∧
    (∫X : G.Moduli g n (fun _ => 0),
      (generalPlanarStarWindowSum T g n 2 (capCounts k)
        (pairLengthTest L (fun R => ENNReal.ofReal (F R))) X).toReal
        ∂wpProbability G g n) =
      ∫R in Icc (0 : Fin 2 → ℝ) (fun _ => L),
        F R*physicalTerm P g n k.val.1.val k.val.2.val R*(R 0*R 1) := by
  have hm : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      generalPlanarStarWindowSum T g n 2 (capCounts k)
        (pairLengthTest L (fun R => ENNReal.ofReal (F R))) X) := by
    exact Measurable.tsum fun o => MI.orbitSum_measurable o.val _
      (pairLengthTest_measurable L _ (ENNReal.measurable_ofReal.comp hF))
  have he := typed_star_lintegral H T MI hg hn k hkn L F hF hF0 C hbound
  have hNN : (∫⁻X : G.Moduli g n (fun _ => 0),
      generalPlanarStarWindowSum T g n 2 (capCounts k)
        (pairLengthTest L (fun R => ENNReal.ofReal (F R))) X
        ∂wpProbability G g n) ≠ ⊤ := by rw [he];exact ENNReal.ofReal_ne_top
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hNN,?_⟩
  rw [integral_toReal hm.aemeasurable (ae_lt_top hm hNN),he,
    ENNReal.toReal_ofReal (mul_nonneg (by
      have hV : 0 ≤ volumeModel P g n :=
        (diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable;omega)).le
      positivity)
      (integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
        exact mul_nonneg (hF0 R) (mul_nonneg
          (star_integrand_nonnegative (G:=G) hg hkn (capCounts_stable k) R hR.1)
          (mul_nonneg (hR.1 0) (hR.1 1)))))),
    ←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun R => by
    dsimp only
    rw [←physical_star_prefactor P g n k R]
    ring)


end WP.V5.PositiveFixedSimple

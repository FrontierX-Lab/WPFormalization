import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Density
import Papers.WP.Proof.Geometry.ActualCuspSimplePairErrors.Moment

/-! Actual signed-real integral of a NONNEGATIVE physical pair test. The
NN cut law is converted only after genuine integrability is supplied. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology BigOperators ENNReal
universe u v w z
namespace WP.V5.SphereSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.IntersectingPairs WP.V5.DenseSimple
open WP.V5.SimplePairErrors WP.V5.Stage1.RegularizedHeat.HeatExpectation
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include MI in
theorem actual_disjoint_pair_real_integral {g n : ℕ} (hn : 3 ≤ n)
    (L : ℝ) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (C : ℝ)
    (hbound : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F x| ≤ C) :
    (∫ X : G.Moduli g n (fun _ => 0), selectedSum H X L (Disjoint H T) F
      ∂wpProbability G g n) = (cuspVolume G g n)⁻¹*
      ∑ o : T.Orbit g n 2, (T.coefficient o).toReal*
        ∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L),
          F x*actualCutVolumePolynomial G (T.cut o) x*(x 0*x 1) := by
  let J (o : T.Orbit g n 2) := ∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L),
    F x*actualCutVolumePolynomial G (T.cut o) x*(x 0*x 1)
  have hJ0 (o : T.Orbit g n 2) : 0 ≤ J o := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [←volumeProduct_eq_actualCutVolumePolynomial G (T.cut o) (T.cut_stable o) x hx.1]
    exact mul_nonneg (mul_nonneg (hF0 x) (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)))
      (mul_nonneg (hx.1 0) (hx.1 1))
  have hcoef (o : T.Orbit g n 2) : T.coefficient o ≠ ⊤ := by
    unfold MulticurveTopology.coefficient
    exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (T.cut o).orientationStabilizerIndex_pos.ne')
  have hNN : (∫⁻ X : G.Moduli g n (fun _ => 0),
      selectedSum H X L (Disjoint H T) (fun x => ENNReal.ofReal (F x))
        ∂G.wpMeasure g n (fun _ => 0)) =
      ∑ o : T.Orbit g n 2, T.coefficient o*ENNReal.ofReal (J o) := by
    rw [disjoint_pair_wp_lintegral_large_cusp H T MI (g:=g) hn L (fun x => ENNReal.ofReal (F x))
      (ENNReal.measurable_ofReal.comp hF)]
    apply Finset.sum_congr rfl
    intro o _
    rw [actual_cut_orthant_ofReal (T.cut o) (T.cut_stable o) L F hF hF0 C hbound]
  have hi := actual_disjoint_pair_integrable_large_cusp H T MI (g:=g) hn L F hF hF0 C hbound
  have hsnon (X : G.Moduli g n (fun _ => 0)) : 0 ≤ selectedSum H X L (Disjoint H T) F := by
    unfold selectedSum
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> first | exact hF0 _ | exact le_rfl)
  calc
    _ = (∫⁻ X : G.Moduli g n (fun _ => 0),
        selectedSum H X L (Disjoint H T) (fun x => ENNReal.ofReal (F x))
          ∂wpProbability G g n).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hsnon) hi.aestronglyMeasurable]
      congr 1
      apply lintegral_congr
      intro X
      exact (selectedSum_ofReal_nonnegative H X L _ F hF0).symm
    _ = _ := by
      rw [wpProbability,lintegral_smul_measure,smul_eq_mul,hNN,
        ENNReal.toReal_mul,ENNReal.toReal_inv,
        ENNReal.toReal_sum (fun o _ => ENNReal.mul_ne_top (hcoef o) ENNReal.ofReal_ne_top)]
      change (cuspVolume G g n)⁻¹*_=_
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hJ0 o)]

end WP.V5.SphereSimple

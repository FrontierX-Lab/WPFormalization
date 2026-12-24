import Papers.WP.Proof.Geometry.ActualCuspSimplePairErrors.Diagonal
import Papers.WP.Proof.Geometry.SimplePairMoments.DisjointIntegration
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.FixedCutVolumePolynomial
import Papers.WP.Proof.RandomGeometry.PantsBoxLintegral

/-! The genuine ordered disjoint-simple-pair law for all genera at large
cusp count. The original classical MI exceptions are excluded by n≥3. -/
noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators ENNReal
universe u v w z
namespace WP.V5.SimplePairErrors
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.RegularizedHeat.HeatExpectation
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include MI in
theorem disjoint_pair_wp_lintegral_large_cusp {g n : ℕ} (hn : 3 ≤ n)
    (L : ℝ) (F : (Fin 2 → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X : G.Moduli g n (fun _ => 0), selectedSum H X L (Disjoint H T) F
      ∂G.wpMeasure g n (fun _ => 0)) =
      ∑ o : T.Orbit g n 2, T.coefficient o *
        ∫⁻ x : Fin 2 → ℝ in {x | ∀ i, 0 ≤ x i},
          pairLengthTest L F x*ENNReal.ofReal ((T.cut o).volumeProduct G x)*
            ∏ i, ENNReal.ofReal (x i) := by
  simp_rw [disjointSum_eq_orbitSum H T]
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o _
    (pairLengthTest_measurable L F hF))]
  apply Finset.sum_congr rfl
  intro o _
  exact MI.orbit_integral o (by unfold WP.Stable; omega)
    (by intro h; have := Prod.mk.inj h; omega)
    (by intro h; have := Prod.mk.inj h; omega) _ (pairLengthTest_measurable L F hF)

theorem actual_cut_weight_integrable {n : ℕ} (D : MulticurveCutData n 2)
    (L : ℝ) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F) (C : ℝ)
    (hbound : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F x| ≤ C) :
    IntegrableOn (fun x => F x * actualCutVolumePolynomial G D x * (x 0*x 1))
      (Icc (0 : Fin 2 → ℝ) (fun _ => L)) := by
  have hc : Continuous (fun x : Fin 2 → ℝ =>
      actualCutVolumePolynomial G D x*(x 0*x 1)) :=
    (actualCutVolumePolynomial_continuous G D).mul (by fun_prop)
  have hI : IntegrableOn (fun x : Fin 2 → ℝ =>
      C*‖actualCutVolumePolynomial G D x*(x 0*x 1)‖)
      (Icc (0 : Fin 2 → ℝ) (fun _ => L)) := hc.integrableOn_Icc.norm.const_mul C
  have hm : Measurable (fun x : Fin 2 → ℝ =>
      F x*actualCutVolumePolynomial G D x*(x 0*x 1)) :=
    (hF.mul (actualCutVolumePolynomial_continuous G D).measurable).mul (by fun_prop)
  apply Integrable.mono' hI hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  change ‖F x*actualCutVolumePolynomial G D x*(x 0*x 1)‖ ≤
    C*‖actualCutVolumePolynomial G D x*(x 0*x 1)‖
  rw [mul_assoc,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hbound x hx) (norm_nonneg _)

theorem actual_cut_orthant_ofReal {n : ℕ} (D : MulticurveCutData n 2)
    (hD : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (L : ℝ) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (C : ℝ)
    (hbound : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F x| ≤ C) :
    (∫⁻ x : Fin 2 → ℝ in {x | ∀ i, 0 ≤ x i},
      pairLengthTest L (fun x => ENNReal.ofReal (F x)) x *
        ENNReal.ofReal (D.volumeProduct G x)*∏ i, ENNReal.ofReal (x i)) =
      ENNReal.ofReal (∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L),
        F x*actualCutVolumePolynomial G D x*(x 0*x 1)) := by
  have he : (fun x => pairLengthTest L (fun x => ENNReal.ofReal (F x)) x *
      ENNReal.ofReal (D.volumeProduct G x)*∏ i, ENNReal.ofReal (x i)) =
      fun x => (if ∀ i, x i ≤ L then (1 : ℝ≥0∞) else 0)*
        (ENNReal.ofReal (F x)*ENNReal.ofReal (D.volumeProduct G x)*∏ i, ENNReal.ofReal (x i)) := by
    funext x
    by_cases hx : ∀ i, x i ≤ L <;> simp [pairLengthTest,hx]
  rw [he,pants_lintegral_orthant_upper,pantsBoxMeasure_eq_restrict]
  have hnon : 0 ≤ᵐ[volume.restrict (Icc (0 : Fin 2 → ℝ) (fun _ => L))]
      (fun x => F x*actualCutVolumePolynomial G D x*(x 0*x 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [←volumeProduct_eq_actualCutVolumePolynomial G D hD x hx.1]
    exact mul_nonneg (mul_nonneg (hF0 _) (Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)))
      (mul_nonneg (hx.1 0) (hx.1 1))
  rw [ofReal_integral_eq_lintegral_ofReal
    (actual_cut_weight_integrable (G:=G) D L F hF C hbound) hnon]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [←volumeProduct_eq_actualCutVolumePolynomial G D hD x hx.1]
  have hv : 0 ≤ D.volumeProduct G x := Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  have hFp : 0 ≤ F x*D.volumeProduct G x := mul_nonneg (hF0 x) hv
  rw [ENNReal.ofReal_mul hFp,ENNReal.ofReal_mul (hF0 x),
    ENNReal.ofReal_mul (hx.1 0),Fin.prod_univ_two]

end WP.V5.SimplePairErrors

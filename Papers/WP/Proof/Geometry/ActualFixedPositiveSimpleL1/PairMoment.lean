import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.StarFixedMean
import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.Nested
import Papers.WP.Proof.Geometry.ActualCuspSimplePairErrors.Diagonal
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.PairMoment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Topology ENNReal
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.RegularizedHeat.CuspDensePrefix WP.V5.DenseSimple
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A T) (B : SourceBundle A AC.complete_domain)

include B MI in
theorem actual_fixed_pair_envelope (g : ℕ) (hg : 1≤g)
    (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop,
      Integrable (fun X : G.Moduli g i (fun _ => 0) =>
        typeSum H X k L f*typeSum H X l L f) (wpProbability G g i) ∧
      Integrable (fun X : G.Moduli g i (fun _ => 0) =>
        pairEnvelope H T X L k l f C) (wpProbability G g i) ∧
      (∫X : G.Moduli g i (fun _ => 0),
        typeSum H X k L f*typeSum H X l L f ∂wpProbability G g i) /
        (i : ℝ)^2 ≤
      (∫X : G.Moduli g i (fun _ => 0),
        pairEnvelope H T X L k l f C ∂wpProbability G g i) / (i : ℝ)^2) ∧
    Tendsto (fun i => (∫X : G.Moduli g i (fun _ => 0),
      pairEnvelope H T X L k l f C ∂wpProbability G g i) / (i : ℝ)^2)
      atTop (𝓝 ((∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P k t)*
        (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P l t))) := by
  have hd0 := WP.V5.SimplePairErrors.actual_diagonal_cusp_second_scale H T MI
    (fun _=>g) id tendsto_id (tendsto_const_div_atTop_nhds_zero_nat (g:ℝ)) L hL f hf C hbound
  dsimp only [id] at hd0
  have hdNonneg (n : ℕ) (X : G.Moduli g n (fun _=>0)) : 0≤diagonalWeightSum H X L f f := by
    rw [diagonalWeightSum_eq_single]
    exact Finset.sum_nonneg (fun _ _=>mul_self_nonneg _)
  have hdLimit : Tendsto (fun i : ℕ => (∫X : G.Moduli g i (fun _=>0),
      diagonalWeightSum H X L f f ∂wpProbability G g i)/(i:ℝ)^2) atTop (𝓝 0) := by
    simpa only [abs_of_nonneg (hdNonneg _ _)] using hd0.2
  have hD := And.intro hd0.1 hdLimit
  have hS := actual_typed_star_fixed_mean H T MI k l hk hl g hg L hL f hf hf0 C hbound
  have hR := actual_nested_fixed_mean_zero T MI g hg ![k,l]
    (fun _=>Icc (0:ℝ) L) (fun _=>measurableSet_Icc) L hL (fun _=>Subset.rfl)
  have hI := WP.V5.SimplePairErrors.actual_intersecting_cusp_second_scale H T MI A AC B
    (fun _=>g) id tendsto_id (tendsto_const_div_atTop_nhds_zero_nat (g:ℝ)) L hL
    f f hf hf C C hbound hbound
  dsimp only [id] at hI
  have hdata : ∀ᶠi in atTop,
      Integrable (fun X : G.Moduli g i (fun _ => 0) =>
        pairEnvelope H T X L k l f C) (wpProbability G g i) := by
    filter_upwards [hD.1,hS.1,hR.1,hI.1] with i hdi hsi hri hii
    exact ((hdi.add hsi).add (hri.const_mul (C^2))).add hii.abs
  refine ⟨?_,?_⟩
  · filter_upwards [hdata] with i hi
    have hgi := hg
    have hprod : Integrable (fun X : G.Moduli g i (fun _ => 0) =>
        typeSum H X k L f*typeSum H X l L f) (wpProbability G g i) := by
      apply Integrable.mono' hi
        ((typeSum_real_measurable H T MI hgi k L f hf).mul
          (typeSum_real_measurable H T MI hgi l L f hf)).aestronglyMeasurable
      exact Eventually.of_forall (fun X => by
        rw [Real.norm_eq_abs,abs_of_nonneg (by
          unfold typeSum
          exact mul_nonneg (Finset.sum_nonneg (fun _ _ => hf0 _))
            (Finset.sum_nonneg (fun _ _ => hf0 _)))]
        exact actual_pair_le_envelope H T hgi X L k l f hf0 C hbound)
    exact ⟨hprod,hi,div_le_div_of_nonneg_right
      (integral_mono hprod hi (fun X => actual_pair_le_envelope H T hgi X L k l f hf0 C hbound))
      (sq_nonneg _)⟩
  · have ht := ((hD.2.add hS.2).add (hR.2.const_mul (C^2))).add hI.2
    simp only [zero_add,mul_zero,add_zero] at ht
    apply ht.congr'
    filter_upwards [hD.1,hS.1,hR.1,hI.1] with i hdi hsi hri hii
    unfold pairEnvelope
    have he3 := integral_add ((hdi.add hsi).add (hri.const_mul (C^2))) hii.abs
    have he2 := integral_add (hdi.add hsi) (hri.const_mul (C^2))
    have he1 := integral_add hdi hsi
    simp only [Pi.add_apply] at he3 he2 he1
    rw [he3,he2,he1,integral_const_mul,add_div,add_div,add_div]
    ring

end WP.V5.PositiveFixedSimple

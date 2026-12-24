import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.StarMean
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.PairBounds
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.PairFinite
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Diagonal
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.TypeMean

/-! Genuine actual fixed-type pair moments. The upper envelope consists
only of the exact star term and original diagonal/nested/intersecting
contributions, whose expectations have already been proved. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators ENNReal
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H)

def pairEnvelope {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (k l : ℕ) (f : ℝ → ℝ) (C : ℝ) : ℝ :=
  diagonalWeightSum H X L f f +
  (generalPlanarStarWindowSum T g n 2 ![k,l]
    (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1)))) X).toReal +
  C^2*(generalPlanarRemainderWindowSum T g n 2 ![k,l]
    (pantsWindowTest (fun _ => Icc (0 : ℝ) L)) X).toReal +
  |WP.V5.Stage1.IntersectingPairs.weightedSum H T X L
    (fun R => f (R 0)*f (R 1))|

theorem actual_pair_le_envelope {g n : ℕ} (hg : 1 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (k l : ℕ)
    (f : ℝ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    typeSum H X k L f*typeSum H X l L f ≤ pairEnvelope H T X L k l f C := by
  have hs := (actual_star_remainder_finite T hg X ![k,l] L
    (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1))))
    (fun x => by unfold pairLengthTest;split_ifs <;> simp)
    (fun x hx => by simp only [pairLengthTest,ite_eq_right hx])).1
  have hr := (actual_star_remainder_finite T hg X ![k,l] L
    (pantsWindowTest (fun _ => Icc (0 : ℝ) L))
    (fun x => by unfold pantsWindowTest;split_ifs <;> simp)
    (fun x hx => by
      unfold pantsWindowTest
      rw [ite_eq_right]
      exact fun hm => hx (fun i => (hm i).2))).2
  exact (typed_product_real_upper H T hg X L k l f hf0 C hbound hs hr).trans
    (add_le_add le_rfl (le_abs_self _))

variable (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
theorem actual_fixed_pair_dense_envelope (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop,
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        typeSum H X k L f*typeSum H X l L f) (wpProbability G (gs i) (ns i)) ∧
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        pairEnvelope H T X L k l f C) (wpProbability G (gs i) (ns i)) ∧
      (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
        typeSum H X k L f*typeSum H X l L f ∂wpProbability G (gs i) (ns i)) /
        (ns i : ℝ)^2 ≤
      (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
        pairEnvelope H T X L k l f C ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ)^2) ∧
    Tendsto (fun i => (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      pairEnvelope H T X L k l f C ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ)^2)
      atTop (𝓝 ((∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P k t)*
        (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P l t))) := by
  have hD := actual_diagonal_dense_second_scale H T MI gs ns hg hd L hL f hf C hbound
  have hS := actual_typed_star_dense_mean H T MI k l hk hl gs ns hg hd L hL f hf hf0 C hbound
  have hR := actual_nested_dense_mean_zero T MI gs ns hg hd ![k,l]
    (fun _ => Icc (0 : ℝ) L) (fun _ => measurableSet_Icc) L hL (fun _ => Subset.rfl)
  have hI := actual_intersecting_dense_second_scale H T MI A AC B gs ns hg hd L hL
    f f hf hf C C hbound hbound
  have hdata : ∀ᶠi in atTop,
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        pairEnvelope H T X L k l f C) (wpProbability G (gs i) (ns i)) := by
    filter_upwards [hD.1,hS.1,hR.1,hI.1] with i hdi hsi hri hii
    exact ((hdi.add hsi).add (hri.const_mul (C^2))).add hii.abs
  refine ⟨?_,?_⟩
  · filter_upwards [hdata,hg.eventually_ge_atTop 1] with i hi hgi
    have hprod : Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        typeSum H X k L f*typeSum H X l L f) (wpProbability G (gs i) (ns i)) := by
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

end WP.V5.DenseSimple

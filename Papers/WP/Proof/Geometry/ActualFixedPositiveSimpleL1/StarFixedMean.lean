import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.StarMean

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
  (MI : MirzakhaniIntegration G H T)

include MI in
theorem actual_typed_star_fixed_mean (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (g : ℕ) (hg : 1≤g)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli g i (fun _ => 0) =>
      (generalPlanarStarWindowSum T g i 2 ![k,l]
        (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1)))) X).toReal)
        (wpProbability G g i)) ∧
    Tendsto (fun i => (∫X : G.Moduli g i (fun _ => 0),
      (generalPlanarStarWindowSum T g i 2 ![k,l]
        (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1)))) X).toReal
        ∂wpProbability G g i) / (i : ℝ)^2) atTop
      (𝓝 ((∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P k t)*
        (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P l t))) := by
  have hF : Measurable (fun R : Fin 2 → ℝ => f (R 0)*f (R 1)) := by fun_prop
  have hbd : ∀ R ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |f (R 0)*f (R 1)| ≤ C^2 := by
    intro R hR
    rw [abs_mul,pow_two]
    exact mul_le_mul (hbound _ ⟨hR.1 0,hR.2 0⟩) (hbound _ ⟨hR.1 1,hR.2 1⟩)
      (abs_nonneg _) ((abs_nonneg _).trans (hbound _ ⟨hR.1 0,hR.2 0⟩))
  have hgood : ∀ᶠ i : ℕ in atTop, k+l+3 ≤ i := eventually_ge_atTop _
  have hmean : ∀ᶠi in atTop,
      Integrable (fun X : G.Moduli g i (fun _ => 0) =>
        (generalPlanarStarWindowSum T g i 2 ![k,l]
          (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1)))) X).toReal)
          (wpProbability G g i) ∧
      (∫X : G.Moduli g i (fun _ => 0),
        (generalPlanarStarWindowSum T g i 2 ![k,l]
          (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1)))) X).toReal
          ∂wpProbability G g i) =
        ∫R in Icc (0 : Fin 2 → ℝ) (fun _ => L),
          (f (R 0)*f (R 1))*physicalTerm P g i k l R*(R 0*R 1) := by
    filter_upwards [hgood] with i hi
    let kt : CapType i :=
      ⟨(⟨k,by omega⟩,⟨l,by omega⟩),hk,hl⟩
    exact actual_typed_star_integral_positive H T MI hg (by omega) kt
      (by simp only [capCounts,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]; dsimp only [kt]; omega) L _ hF
      (fun R => mul_nonneg (hf0 _) (hf0 _)) (C^2) hbd
  refine ⟨hmean.mono (fun _ h => h.1),?_⟩
  have ht := two_cap_weighted_fixed_limit P G k l hk hl g hg L hL
    (fun R => f (R 0)*f (R 1)) hF (C^2) hbd
  rw [two_cap_product_integral] at ht
  apply ht.congr'
  filter_upwards [hmean] with i hi
  rw [hi.2,integral_div]

end WP.V5.PositiveFixedSimple

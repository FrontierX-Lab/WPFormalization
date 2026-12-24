import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.PairUniform
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.PositiveMI

/-! Exact actual fixed-type star integrals and their critical product.
The unnormalized cusp factors and the two waist Jacobians occur once. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators ENNReal
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.TwoPlanarCaps
open WP.V5.Stage1.SimplePairs
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

theorem two_cap_product_integral (P : PsiTheory) (k l : ℕ) (L : ℝ) (f : ℝ → ℝ) :
    (∫R in Icc (0 : Fin 2 → ℝ) (fun _ => L),
      (f (R 0)*f (R 1))*(criticalPlanarAllocationDensity P k (R 0)*
        criticalPlanarAllocationDensity P l (R 1))*(R 0*R 1)) =
      (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P k t)*
        (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P l t) := by
  have hset : Icc (0 : Fin 2 → ℝ) (fun _ => L) =
      Set.univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) L) := by
    ext R
    simp only [mem_Icc,mem_univ_pi,Pi.le_def]
    exact (forall_and).symm
  let ks : Fin 2 → ℕ := ![k,l]
  have hfun : (fun R : Fin 2 → ℝ => (f (R 0)*f (R 1))*
      (criticalPlanarAllocationDensity P k (R 0)*
        criticalPlanarAllocationDensity P l (R 1))*(R 0*R 1)) =
      fun R => ∏i : Fin 2, f (R i)*(R i)*criticalPlanarAllocationDensity P (ks i) (R i) := by
    funext R
    rw [Fin.prod_univ_two]
    dsimp only [ks,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  rw [hfun,hset,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin 2) (t : ℝ) =>
      f t*t*criticalPlanarAllocationDensity P (ks i) t),Fin.prod_univ_two]
  rfl

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

include MI in
theorem actual_typed_star_integral {g n : ℕ} (hg : 3 ≤ g) (hn : 1 ≤ n)
    (k : CapType n) (L : ℝ) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F)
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
  have he := typed_lintegral_ofReal H T MI hg hn k L F hF hF0 C hbound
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
      (integral_nonneg_of_ae (physical_test_nonneg P G g n (by omega) k L F hF0))),
    ←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun R => by
    dsimp only
    rw [←physical_star_prefactor P g n k R]
    ring)

include MI in
theorem actual_typed_star_dense_mean (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      (generalPlanarStarWindowSum T (gs i) (ns i) 2 ![k,l]
        (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1)))) X).toReal)
        (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      (generalPlanarStarWindowSum T (gs i) (ns i) 2 ![k,l]
        (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1)))) X).toReal
        ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ)^2) atTop
      (𝓝 ((∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P k t)*
        (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarAllocationDensity P l t))) := by
  have hF : Measurable (fun R : Fin 2 → ℝ => f (R 0)*f (R 1)) := by fun_prop
  have hbd : ∀ R ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |f (R 0)*f (R 1)| ≤ C^2 := by
    intro R hR
    rw [abs_mul,pow_two]
    exact mul_le_mul (hbound _ ⟨hR.1 0,hR.2 0⟩) (hbound _ ⟨hR.1 1,hR.2 1⟩)
      (abs_nonneg _) ((abs_nonneg _).trans (hbound _ ⟨hR.1 0,hR.2 0⟩))
  have hgood := (hg.eventually_ge_atTop 3).and
    ((cusps_tendsto gs ns hg hd).eventually_ge_atTop (max 1 (max k l)))
  have hmean : ∀ᶠi in atTop,
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        (generalPlanarStarWindowSum T (gs i) (ns i) 2 ![k,l]
          (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1)))) X).toReal)
          (wpProbability G (gs i) (ns i)) ∧
      (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
        (generalPlanarStarWindowSum T (gs i) (ns i) 2 ![k,l]
          (pairLengthTest L (fun R => ENNReal.ofReal (f (R 0)*f (R 1)))) X).toReal
          ∂wpProbability G (gs i) (ns i)) =
        ∫R in Icc (0 : Fin 2 → ℝ) (fun _ => L),
          (f (R 0)*f (R 1))*physicalTerm P (gs i) (ns i) k l R*(R 0*R 1) := by
    filter_upwards [hgood] with i hi
    let kt : CapType (ns i) :=
      ⟨(⟨k,by omega⟩,⟨l,by omega⟩),hk,hl⟩
    exact actual_typed_star_integral H T MI hi.1 (by omega) kt L _ hF
      (fun R => mul_nonneg (hf0 _) (hf0 _)) (C^2) hbd
  refine ⟨hmean.mono (fun _ h => h.1),?_⟩
  have ht := two_cap_weighted_density_limit P G k l hk hl gs ns hg hd L hL
    (fun R => f (R 0)*f (R 1)) hF (C^2) hbd
  rw [two_cap_product_integral] at ht
  apply ht.congr'
  filter_upwards [hmean] with i hi
  rw [hi.2,integral_div]

end WP.V5.DenseSimple

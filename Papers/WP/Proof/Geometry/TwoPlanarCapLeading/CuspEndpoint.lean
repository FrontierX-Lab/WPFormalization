import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.RealMI
import Papers.WP.Proof.Coefficients.V5BoundedDenseCapRoot.SourceFactorization
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Cap
import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.CriticalPlanarDensity
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Volumes

/-! The whole two-cap star at the Appendix U.1 endpoint, on the original
ordered simple-waist catalogue and the same WP probability measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
open scoped Classical BigOperators Topology
universe u v w z

namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.CoefficientsVolume.PlanarCap
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.BoundedCapRoot
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit

private theorem two_cap_prefactor (n p x a z : ℝ)
    (hn : n ≠ 0) (hp : p ≠ 0) (hx : x ≠ 0) (ha : a ≠ 0) :
    ((p*x)^2)⁻¹ * (z/(n*x⁻¹^2*a)) = (n/(p^2*a)*z)/n^2 := by
  field_simp [hn,hp,hx,ha]
  <;> ring

/-- The two running waist lengths remain independent. The limit contains
the product of the original critical simple intensities with both caps. -/
theorem original_dense_two_cap_density_moving (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (Rs : ℕ → Fin 2 → ℝ)
    (hRs : ∀ j i, Rs j i ∈ Icc (0 : ℝ) L) :
    Tendsto (fun j => cutDensity P (gs j) (ns j) (Rs j)/(ns j : ℝ)^2 -
      criticalPlanarDensity P G (Rs j 0)*criticalPlanarDensity P G (Rs j 1)) atTop (𝓝 0) := by
  let Box := {R : Fin 2 → ℝ | ∀ i, R i ∈ Icc (0 : ℝ) L}
  let x := fun j => primitiveSaddleX (gs j) (ns j)
  let B (R : Fin 2 → ℝ) := criticalBoundaryProduct R *
    capProductValue P G 2 (fun _ => 1) (fun i _ => R i) xCritical
  let E (g n : ℕ) (R : Fin 2 → ℝ) :=
    sourceCapRootError P G 2 (fun _ => 1) (fun i _ => R i) g n 0 2 R
  have hE : Tendsto (fun j => E (gs j) (ns j) (Rs j)) atTop (𝓝 0) :=
    WP.V5.DenseLeading.dense_sequential_transfer Box (fun _ => 0)
      (fun _ => ⟨le_rfl,hL⟩) E
      (fun n hn ls hls => source_cap_root_varying_box P G 2 (fun _ => 1)
        (fun _ => le_rfl) (fun _ => by decide) L hL (fun j i _ => ls j i)
        (fun j i _ => hls j i) n hn 0 2 (Or.inr rfl) ls hls) gs ns hg hd Rs hRs
  have hx : Tendsto x atTop (𝓝 xCritical) := WP.V5.DenseSimple.saddle_dense gs ns hg hd
  let D (t : ℝ) := ((2*Real.pi^2)*t)^2
  have hDpos : 0 < D xCritical := sq_pos_of_pos
    (mul_pos (by positivity) WP.Analysis.xCritical_pos_parameter)
  have hD : Tendsto (fun j => (D (x j))⁻¹) atTop (𝓝 (D xCritical)⁻¹) :=
    ((hx.const_mul (2*Real.pi^2)).pow 2).inv₀ hDpos.ne'
  obtain ⟨M,_,hM⟩ := two_cap_value_bound P G L
  obtain ⟨K,hK,hkb⟩ := boundaryFactor_product_uniform_compact_bound 2 L
  have hBound : ∀ᶠ j in atTop, |B (Rs j)| ≤ K*M := Eventually.of_forall fun j => by
    have hcap := hM (Rs j) (hRs j) xCritical ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩
    have hB₀ : 0 ≤ criticalBoundaryProduct (Rs j) :=
      Finset.prod_nonneg (fun i _ => (boundaryFactor_pos _ _).le)
    have hb := hkb y₀ ⟨y₀_pos.le,le_rfl⟩ (Rs j) (hRs j)
    dsimp only [B]
    rw [abs_mul,abs_of_nonneg hB₀,abs_of_nonneg hcap.1]
    exact mul_le_mul hb hcap.2 hcap.1 (zero_le_one.trans hK)
  have ht1 := hD.mul hE
  have hDsub : Tendsto (fun j => (D (x j))⁻¹ - (D xCritical)⁻¹) atTop (𝓝 0) := by
    simpa only [sub_self] using hD.sub_const (D xCritical)⁻¹
  have ht2 := bdd_le_mul_tendsto_zero' (K*M) hBound hDsub
  have ht := ht1.add ht2
  simp only [mul_zero,zero_add] at ht
  have hn := WP.V5.DenseSimple.cusps_tendsto gs ns hg hd
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 2,hn.eventually_ge_atTop 2] with j hgj hnj
  have hnR : 0 < (ns j : ℝ) := by exact_mod_cast (show 0 < ns j by omega)
  have hB : (D xCritical)⁻¹ * B (Rs j) =
      criticalPlanarDensity P G (Rs j 0)*criticalPlanarDensity P G (Rs j 1) := by
    dsimp only [B,D]
    rw [WP.V5.Local.SphereFamily.actual_cap_product_is_planar_closed P G 2 (fun _ => 1)
      (fun _ => rfl) (fun i _ => Rs j i) (fun i _ => (hRs j i).1) xCritical
      ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩, Fin.prod_univ_two]
    unfold criticalPlanarDensity criticalBoundaryProduct
    rw [Fin.prod_univ_two,div_mul_div_comm,←pow_two,div_eq_inv_mul]
    ring
  have hN : (D (x j))⁻¹ * (E (gs j) (ns j) (Rs j)+B (Rs j)) =
      cutDensity P (gs j) (ns j) (Rs j)/(ns j : ℝ)^2 := by
    rw [cutDensity_cauchy P G _ _ hgj (by omega) _ (fun i => (hRs j i).1)]
    have hc := (GraphCoefficient.marked_coefficient_pos P (gs j) 1 (ns j-1)
      (by decide) (by unfold WP.Stable; omega)).ne'
    have he : E (gs j) (ns j) (Rs j)+B (Rs j) =
        PowerSeries.coeff (ns j) (boundedCapRootSeries P G 2 (fun _ => 1)
          (fun i _ => Rs j i) (gs j) 2 (Rs j)) /
        ((ns j : ℝ)*(x j)⁻¹^2*realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1)) := by
      dsimp only [E,B,sourceCapRootError,x]
      norm_num only [Nat.sub_zero, Nat.reduceSub, pow_one, Int.natCast_zero,
        zero_sub, zpow_neg, zpow_ofNat, sub_add_cancel, inv_pow]
    rw [he]
    simp only [boundedCapRootSeries,capProductSeries,Fin.prod_univ_two]
    dsimp only [D]
    exact two_cap_prefactor (ns j : ℝ) (2*Real.pi^2) (x j) _ _
      hnR.ne' (by positivity) (general_planar_saddle_mem (gs j) (ns j) (by omega) hnj).1.ne' hc
  rw [←hN,←hB]
  ring

private def criticalPairDensity (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (R : Fin 2 → ℝ) : ℝ :=
  criticalPlanarDensity P G (R 0)*criticalPlanarDensity P G (R 1)

private theorem original_dense_two_cap_density_uniform (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) :
    TendstoUniformlyOn (fun j R => cutDensity P (gs j) (ns j) R/(ns j : ℝ)^2)
      (criticalPairDensity P G) atTop (Icc (0 : Fin 2 → ℝ) (fun _ => L)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra h
  have hb : ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ ∃ R : Fin 2 → ℝ,
      R ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L) ∧
      ¬dist (criticalPairDensity P G R) (cutDensity P (gs j) (ns j) R/(ns j : ℝ)^2) < ε := by
    simpa only [Filter.eventually_atTop,not_exists,not_forall,not_le,not_lt,not_and,exists_prop] using h
  choose js hjs Rs hRs herr using hb
  have htjs : Tendsto js atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (hjs j)
  have ht := original_dense_two_cap_density_moving P G (gs ∘ js) (ns ∘ js)
    (hg.comp htjs) (hd.comp htjs) L hL Rs (fun j i => ⟨(hRs j).1 i,(hRs j).2 i⟩)
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact herr j (by simpa only [criticalPairDensity,Function.comp_def,Real.dist_eq,sub_zero,abs_sub_comm]
    using hj)

private theorem endpoint_density_test_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F)
    (C : ℝ) (hbound : ∀ R ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F R| ≤ C) :
    Tendsto (fun j => ∫ R in Icc (0 : Fin 2 → ℝ) (fun _ => L),
      F R*cutDensity P (gs j) (ns j) R*(R 0*R 1)/(ns j : ℝ)^2) atTop
      (𝓝 (∫ R in Icc (0 : Fin 2 → ℝ) (fun _ => L), F R*criticalPairDensity P G R*(R 0*R 1))) := by
  have hu := original_dense_two_cap_density_uniform P G gs ns hg hd L hL
  have hc := hu.continuousOn (Frequently.of_forall fun j =>
    ((density_continuous P (gs j) (ns j)).div_const _).continuousOn)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show max 1 B < max 1 B+1 by linarith)
    (fun R hR => (hB ⟨R,hR,rfl⟩).trans (le_max_right _ _))
  let M : ℝ := max 1 C*(max 1 B+1)*(max 1 L)^2
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun j => by
      have hm : AEStronglyMeasurable
          (fun R : Fin 2 → ℝ => F R*(cutDensity P (gs j) (ns j) R/(ns j : ℝ)^2)*(R 0*R 1))
          (volume.restrict (Icc (0 : Fin 2 → ℝ) (fun _ => L))) :=
        (hF.aestronglyMeasurable.mul ((density_continuous P (gs j) (ns j)).div_const _).aestronglyMeasurable).mul
          (show Continuous (fun R : Fin 2 → ℝ => R 0*R 1) by fun_prop).aestronglyMeasurable
      simpa only [mul_div_assoc,div_mul_eq_mul_div,mul_assoc] using hm
  · filter_upwards [hb] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    change ‖F R*cutDensity P (gs j) (ns j) R*(R 0*R 1)/(ns j : ℝ)^2‖ ≤ M
    have hfun : F R*cutDensity P (gs j) (ns j) R*(R 0*R 1)/(ns j : ℝ)^2 =
        F R*(cutDensity P (gs j) (ns j) R/(ns j : ℝ)^2)*(R 0*R 1) := by ring
    rw [hfun]
    simp only [norm_mul,Real.norm_eq_abs]
    have hJ : |R 0*R 1| ≤ (max 1 L)^2 := by
      rw [abs_mul,abs_of_nonneg (hR.1 0),abs_of_nonneg (hR.1 1),pow_two]
      exact mul_le_mul ((hR.2 0).trans (le_max_right _ _)) ((hR.2 1).trans (le_max_right _ _))
        (hR.1 1) (zero_le_one.trans (le_max_left _ _))
    exact mul_le_mul (mul_le_mul ((hbound R hR).trans (le_max_right _ _)) (hj R hR) (abs_nonneg _)
      (zero_le_one.trans (le_max_left _ _))) (by simpa only [abs_mul] using hJ)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  · exact continuous_const.integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    have ht := ((hu.tendsto_at hR).const_mul (F R)).mul_const (R 0*R 1)
    simpa only [mul_div_assoc,div_mul_eq_mul_div,mul_assoc] using ht

private theorem critical_product_integral (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (f : Fin 2 → ℝ → ℝ) :
    (∫ R in Icc (0 : Fin 2 → ℝ) (fun _ => L),
      (f 0 (R 0)*f 1 (R 1))*criticalPairDensity P G R*(R 0*R 1)) =
      (∫ t in Icc 0 L, f 0 t*t*criticalPlanarDensity P G t)*
        (∫ t in Icc 0 L, f 1 t*t*criticalPlanarDensity P G t) := by
  have hset : Icc (0 : Fin 2 → ℝ) (fun _ => L) = Set.univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) L) := by
    ext R
    simp only [mem_Icc,mem_univ_pi,Pi.le_def]
    exact (forall_and).symm
  have hfun : (fun R : Fin 2 → ℝ => (f 0 (R 0)*f 1 (R 1))*criticalPairDensity P G R*(R 0*R 1)) =
      fun R => ∏ i : Fin 2, f i (R i)*(R i)*criticalPlanarDensity P G (R i) := by
    funext R
    rw [Fin.prod_univ_two]
    unfold criticalPairDensity
    ring
  rw [hfun,hset,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin 2) (t : ℝ) => f i t*t*criticalPlanarDensity P G t),
    Fin.prod_univ_two]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- Original leading ordered two-waist product in U.1. All actual cap
allocations are integrated and the two signed bounded tests may differ. -/
theorem original_dense_two_cap_product_wp_moment (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f : Fin 2 → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    (C : Fin 2 → ℝ) (hbound : ∀ i, ∀ t ∈ Icc (0 : ℝ) L, |f i t| ≤ C i) :
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      weightedSum H T X L (fun R => f 0 (R 0)*f 1 (R 1))) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      weightedSum H T X L (fun R => f 0 (R 0)*f 1 (R 1)) ∂wpProbability G (gs j) (ns j)) /
        (ns j : ℝ)^2) atTop
      (𝓝 ((∫ t in Icc 0 L, f 0 t*t*criticalPlanarDensity P G t)*
        (∫ t in Icc 0 L, f 1 t*t*criticalPlanarDensity P G t))) := by
  let F (R : Fin 2 → ℝ) := f 0 (R 0)*f 1 (R 1)
  have hF : Measurable F :=
    ((hf 0).comp (measurable_pi_apply 0)).mul ((hf 1).comp (measurable_pi_apply 1))
  have hC : 0 ≤ C 0 := (abs_nonneg _).trans (hbound 0 0 ⟨le_rfl,hL⟩)
  have hB : ∀ R ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F R| ≤ C 0*C 1 := by
    intro R hR
    unfold F
    rw [abs_mul]
    exact mul_le_mul (hbound 0 _ ⟨hR.1 0,hR.2 0⟩) (hbound 1 _ ⟨hR.1 1,hR.2 1⟩) (abs_nonneg _) hC
  have hgood := (hg.eventually_ge_atTop 3).and ((WP.V5.DenseSimple.cusps_tendsto gs ns hg hd).eventually_ge_atTop 1)
  refine ⟨hgood.mono (fun j hj => weightedSum_integrable H T MI hj.1 hj.2 L F hF _ hB), ?_⟩
  have ht := endpoint_density_test_limit P G gs ns hg hd L hL F hF _ hB
  rw [show (∫ R in Icc (0 : Fin 2 → ℝ) (fun _ => L), F R*criticalPairDensity P G R*(R 0*R 1)) = _ from
    critical_product_integral P G L f] at ht
  apply ht.congr'
  filter_upwards [hgood] with j hj
  rw [weightedSum_mean H T MI hj.1 hj.2 L F hF _ hB,integral_div]

end WP.V5.Stage1.TwoPlanarCaps

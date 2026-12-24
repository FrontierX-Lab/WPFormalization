import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.PairDensity
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Integrals

/-! Uniform physical double-cap densities and bounded Borel testing.
The original two waist coordinates remain independent. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators
universe u v
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.TwoPlanarCaps
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

theorem two_cap_density_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ))
        atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) :
    TendstoUniformlyOn (fun j R => physicalTerm P (gs j) (ns j) k l R/(ns j : ℝ)^2)
      ((fun R : Fin 2 → ℝ => criticalPlanarAllocationDensity P k (R 0)*
        criticalPlanarAllocationDensity P l (R 1))) atTop (Icc (0 : Fin 2 → ℝ) (fun _ => L0)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra h
  have hbad : ∀N : ℕ,∃j : ℕ,N≤ j ∧ ∃R : Fin 2 → ℝ,R∈Icc (0 : Fin 2 → ℝ) (fun _ => L0) ∧
      ¬dist ((fun R : Fin 2 → ℝ => criticalPlanarAllocationDensity P k (R 0)*
        criticalPlanarAllocationDensity P l (R 1)) R) (physicalTerm P (gs j) (ns j) k l R/(ns j :
            ℝ)^2)<ε := by
    simpa only [Filter.eventually_atTop,not_exists,not_forall,not_le,not_lt,not_and,exists_prop]
        using h
  choose js hjs Rs hRs herr using hbad
  have htjs : Tendsto js atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (hjs j)
  have ht := two_cap_density_dense_moving P G k l hk hl (gs ∘ js) (ns ∘ js)
    (hg.comp htjs) (hd.comp htjs)
    L0 hL0 Rs (fun j i => ⟨(hRs j).1 i,(hRs j).2 i⟩)
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  apply herr j
  simpa only [Function.comp_def,Real.dist_eq,sub_zero,abs_sub_comm] using hj

theorem two_cap_weighted_density_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ))
        atTop atTop)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F)
    (C : ℝ) (hbound : ∀ R ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L0), |F R| ≤ C) :
    Tendsto (fun j =>
      ∫R in Icc (0 : Fin 2 → ℝ) (fun _ => L0),F R*physicalTerm P (gs j) (ns j) k l R*(R 0*R
          1)/(ns j : ℝ)^2)
      atTop (𝓝 (∫R in Icc (0 : Fin 2 → ℝ) (fun _ => L0),F R*(fun R : Fin 2 → ℝ =>
          criticalPlanarAllocationDensity P k (R 0)*
        criticalPlanarAllocationDensity P l (R 1)) R*(R 0*R 1))) := by
  have hu := two_cap_density_uniform P G k l hk hl gs ns hg hd L0 hL0
  have hc := hu.continuousOn (Frequently.of_forall fun j => ((show Continuous (physicalTerm P (gs
      j) (ns j) k l) by
        unfold physicalTerm rootEnd oneBoundaryEnd boundaryVolumeModel;fun_prop).div_const
            _).continuousOn)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have htarg : ∀ R ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L0),‖(fun R : Fin 2 → ℝ =>
      criticalPlanarAllocationDensity P k (R 0)*
        criticalPlanarAllocationDensity P l (R 1)) R‖≤ max 1 B :=
    fun R hR => (hB ⟨R,hR,rfl⟩).trans (le_max_right _ _)
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show max 1 B< max 1 B+1 by linarith) htarg
  let M : ℝ := max 1 C*(max 1 B+1)*(max 1 L0)^2
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun j => by
      have hm : AEStronglyMeasurable
          (fun R : Fin 2 → ℝ => F R*(physicalTerm P (gs j) (ns j) k l R/(ns j : ℝ)^2)*(R 0*R 1))
          (volume.restrict (Icc (0 : Fin 2 → ℝ) (fun _ => L0))) :=
        (hF.aestronglyMeasurable.mul ((show Continuous (physicalTerm P (gs j) (ns j) k l) by
        unfold physicalTerm rootEnd oneBoundaryEnd boundaryVolumeModel;fun_prop).div_const
            _).aestronglyMeasurable).mul
          (show Continuous (fun R : Fin 2 → ℝ => R 0*R 1) by fun_prop).aestronglyMeasurable
      simpa only [mul_div_assoc,div_mul_eq_mul_div,mul_assoc] using hm
  · filter_upwards [hb] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    change ‖F R*physicalTerm P (gs j) (ns j) k l R*(R 0*R 1)/(ns j : ℝ)^2‖≤ M
    have hfun : F R*physicalTerm P (gs j) (ns j) k l R*(R 0*R 1)/(ns j : ℝ)^2=
        F R*(physicalTerm P (gs j) (ns j) k l R/(ns j : ℝ)^2)*(R 0*R 1) := by ring
    rw [hfun]
    simp only [norm_mul,Real.norm_eq_abs]
    have hJ : |R 0*R 1|≤(max 1 L0)^2 := by
      rw [abs_mul,abs_of_nonneg (hR.1 0),abs_of_nonneg (hR.1 1),pow_two]
      exact mul_le_mul ((hR.2 0).trans (le_max_right _ _)) ((hR.2 1).trans (le_max_right _ _))
        (hR.1 1) (zero_le_one.trans (le_max_left _ _))
    exact mul_le_mul (mul_le_mul ((hbound R hR).trans (le_max_right _ _)) (hj R hR) (abs_nonneg _)
      (zero_le_one.trans (le_max_left _ _))) (by simpa only [abs_mul] using hJ) (mul_nonneg
          (abs_nonneg _) (abs_nonneg _)) (by positivity)
  · exact (show Continuous (fun _ : Fin 2 → ℝ => M) from continuous_const).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    have ht := ((hu.tendsto_at hR).const_mul (F R)).mul_const (R 0*R 1)
    simpa only [mul_div_assoc,div_mul_eq_mul_div,mul_assoc] using ht


end WP.V5.DenseSimple

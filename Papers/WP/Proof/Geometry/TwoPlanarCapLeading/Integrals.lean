import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Density
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar

lemma density_continuous (P : PsiTheory) (g n : ℕ) : Continuous (cutDensity P g n) := by
  unfold cutDensity
  apply continuous_finsetSum
  intro k _
  apply continuous_finsetSum
  intro l _
  split_ifs
  · unfold physicalTerm rootEnd oneBoundaryEnd boundaryVolumeModel
    fun_prop
  · exact continuous_const

theorem density_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0< lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤ L0) :
    TendstoUniformlyOn (fun j R => cutDensity P (gs j) (ns j) R/(gs j : ℝ)^2)
      (limitingDensity P G lam) atTop (Icc (0 : Fin 2→ℝ) (fun _ => L0)) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra h
  have hbad : ∀N : ℕ,∃j : ℕ,N≤ j ∧ ∃R : Fin 2→ℝ,R∈Icc (0 : Fin 2→ℝ) (fun _ => L0) ∧
      ¬dist (limitingDensity P G lam R) (cutDensity P (gs j) (ns j) R/(gs j : ℝ)^2)<ε := by
    simpa only [Filter.eventually_atTop,not_exists,not_forall,not_le,not_lt,not_and,exists_prop] using h
  choose js hjs Rs hRs herr using hbad
  have htjs : Tendsto js atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (hjs j)
  have ht := density_moving_limit P G (gs ∘ js) (ns ∘ js) (hg.comp htjs) lam hlam (hd.comp htjs)
    L0 hL0 Rs (fun j i => ⟨(hRs j).1 i,(hRs j).2 i⟩)
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  apply herr j
  simpa only [Function.comp_def,Real.dist_eq,sub_zero,abs_sub_comm] using hj

/-- Actual ALL-k,l physical density may be tested against ANY bounded
Borel joint length weight, with both original physical Jacobians retained. -/
theorem weighted_density_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0< lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤ L0) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F)
    (C : ℝ) (hbound : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L0),|F R|≤ C) :
    Tendsto (fun j =>
      ∫R in Icc (0 : Fin 2→ℝ) (fun _ => L0),F R*cutDensity P (gs j) (ns j) R*(R 0*R 1)/(gs j : ℝ)^2)
      atTop (𝓝 (∫R in Icc (0 : Fin 2→ℝ) (fun _ => L0),F R*limitingDensity P G lam R*(R 0*R 1))) := by
  have hu := density_uniform P G gs ns hg lam hlam hd L0 hL0
  have hc := hu.continuousOn (Frequently.of_forall fun j => ((density_continuous P (gs j) (ns j)).div_const _).continuousOn)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have htarg : ∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L0),‖limitingDensity P G lam R‖≤ max 1 B :=
    fun R hR => (hB ⟨R,hR,rfl⟩).trans (le_max_right _ _)
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show max 1 B< max 1 B+1 by linarith) htarg
  let M : ℝ := max 1 C*(max 1 B+1)*(max 1 L0)^2
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall fun j => by
      have hm : AEStronglyMeasurable
          (fun R : Fin 2→ℝ => F R*(cutDensity P (gs j) (ns j) R/(gs j : ℝ)^2)*(R 0*R 1))
          (volume.restrict (Icc (0 : Fin 2→ℝ) (fun _ => L0))) :=
        (hF.aestronglyMeasurable.mul ((density_continuous P (gs j) (ns j)).div_const _).aestronglyMeasurable).mul
          (show Continuous (fun R : Fin 2→ℝ => R 0*R 1) by fun_prop).aestronglyMeasurable
      simpa only [mul_div_assoc,div_mul_eq_mul_div,mul_assoc] using hm
  · filter_upwards [hb] with j hj
    filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    change ‖F R*cutDensity P (gs j) (ns j) R*(R 0*R 1)/(gs j : ℝ)^2‖≤ M
    have hfun : F R*cutDensity P (gs j) (ns j) R*(R 0*R 1)/(gs j : ℝ)^2=
        F R*(cutDensity P (gs j) (ns j) R/(gs j : ℝ)^2)*(R 0*R 1) := by ring
    rw [hfun]
    simp only [norm_mul,Real.norm_eq_abs]
    have hJ : |R 0*R 1|≤(max 1 L0)^2 := by
      rw [abs_mul,abs_of_nonneg (hR.1 0),abs_of_nonneg (hR.1 1),pow_two]
      exact mul_le_mul ((hR.2 0).trans (le_max_right _ _)) ((hR.2 1).trans (le_max_right _ _))
        (hR.1 1) (zero_le_one.trans (le_max_left _ _))
    exact mul_le_mul (mul_le_mul ((hbound R hR).trans (le_max_right _ _)) (hj R hR) (abs_nonneg _)
      (zero_le_one.trans (le_max_left _ _))) (by simpa only [abs_mul] using hJ) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  · exact (show Continuous (fun _ : Fin 2→ℝ => M) from continuous_const).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with R hR
    have ht := ((hu.tendsto_at hR).const_mul (F R)).mul_const (R 0*R 1)
    simpa only [mul_div_assoc,div_mul_eq_mul_div,mul_assoc] using ht

/-- Both limit boundary factors and both K_x functions separate on the
original product Lebesgue measure; no diagonal restriction is used. -/
lemma limiting_product_integral (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam L0 : ℝ) (f : Fin 2→ℝ→ℝ) :
    (∫R in Icc (0 : Fin 2→ℝ) (fun _ => L0),
      (f 0 (R 0)*f 1 (R 1))*limitingDensity P G lam R*(R 0*R 1))=
      (∫t in Icc 0 L0,f 0 t*t*positivePlanarDensity P G lam t)*
        (∫t in Icc 0 L0,f 1 t*t*positivePlanarDensity P G lam t) := by
  have hset : Icc (0 : Fin 2→ℝ) (fun _ => L0)=Set.univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) L0) := by
    ext R
    simp only [mem_Icc,mem_univ_pi,Pi.le_def]
    exact (forall_and).symm
  have hfun : (fun R : Fin 2→ℝ => (f 0 (R 0)*f 1 (R 1))*limitingDensity P G lam R*(R 0*R 1))=
      fun R => ∏i : Fin 2,f i (R i)*(R i)*positivePlanarDensity P G lam (R i) := by
    funext R
    rw [Fin.prod_univ_two]
    unfold limitingDensity
    ring
  rw [hfun,hset,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin 2) (t : ℝ) => f i t*t*positivePlanarDensity P G lam t),Fin.prod_univ_two]

end WP.V5.Stage1.TwoPlanarCaps

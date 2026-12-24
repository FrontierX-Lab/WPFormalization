import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.DensityLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology
universe u v w z
namespace WP.V5.Stage1.PositivePlanar
open Set Filter MeasureTheory WP.External

/-- Uniformity is proved from the actual moving-length theorem on the full
closed length box. It is not a new supplied sup-finiteness hypothesis. -/
theorem planar_density_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) :
    TendstoUniformlyOn (fun j L => planarCutDensity P (gs j) (ns j) L/(gs j : ℝ))
      (positivePlanarDensity P G lam) atTop (Icc 0 L0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra h
  have hbad : ∀N : ℕ,∃j : ℕ, N≤j ∧ ∃L : ℝ,L∈Icc 0 L0 ∧
      ¬dist (positivePlanarDensity P G lam L)
        (planarCutDensity P (gs j) (ns j) L/(gs j : ℝ))<ε := by
    simpa only [Filter.eventually_atTop,not_exists,not_forall,not_le,not_lt,not_and,
      exists_prop] using h
  choose js hjs Ls hLs herr using hbad
  have htjs : Tendsto js atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (hjs j)
  have ht := planar_density_moving_limit P G (gs ∘ js) (ns ∘ js) (hg.comp htjs)
    lam hlam (hd.comp htjs) L0 hL0 Ls hLs
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  apply herr j
  simpa only [Function.comp_def,Real.dist_eq,sub_zero,abs_sub_comm] using hj

/-- The original physical length Jacobian is uniformly retained. -/
lemma planar_jacobian_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) :
    TendstoUniformlyOn (fun j L => L*planarCutDensity P (gs j) (ns j) L/(gs j : ℝ))
      (fun L => L*positivePlanarDensity P G lam L) atTop (Icc 0 L0) := by
  have ht := planar_density_uniform P G gs ns hg lam hlam hd L0 hL0
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hM : 0 < max 1 L0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (ε/max 1 L0) (div_pos hε hM)] with j hj
  intro L hL
  have hh : |planarCutDensity P (gs j) (ns j) L/(gs j : ℝ)-positivePlanarDensity P G lam L|<ε/max 1 L0 := by
    simpa only [Real.dist_eq,abs_sub_comm] using hj L hL
  rw [Real.dist_eq,abs_sub_comm]
  calc
    _ = |L| * |planarCutDensity P (gs j) (ns j) L/(gs j : ℝ)-positivePlanarDensity P G lam L| := by
      rw [←abs_mul]
      congr 1
      ring
    _ ≤ max 1 L0 * |planarCutDensity P (gs j) (ns j) L/(gs j : ℝ)-positivePlanarDensity P G lam L| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [abs_of_nonneg hL.1]
      exact hL.2.trans (le_max_right _ _)
    _ < ε := by nlinarith [(lt_div_iff₀ hM).mp hh]

lemma planar_jacobian_continuous (P : PsiTheory) (g n : ℕ) :
    Continuous (fun L => L*planarCutDensity P g n L/(g : ℝ)) := by
  apply Continuous.div_const
  apply continuous_id.mul
  unfold planarCutDensity
  apply continuous_finsetSum
  intro k _
  split_ifs
  · unfold oneBoundaryEnd boundaryVolumeModel
    fun_prop
  · exact continuous_const

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T)

include T MI in
/-- Terminal actual count first moment for every fixed physical cutoff,
without a collar restriction. The count is the COMPLETE original unoriented
planar subcatalog and the density is lambda/(P*x)*b_Y*K_x. -/
theorem all_planar_count_first_mean (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0≤L0) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),(allPlanarCount H X L0 : ℝ)
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)) atTop
      (𝓝 (∫L in Icc 0 L0,L*positivePlanarDensity P G lam L)) := by
  have huni : TendstoUniformlyOn
      (fun j L => L*planarCutDensity P (gs j) (ns j) L/(gs j : ℝ))
      (fun L => L*positivePlanarDensity P G lam L) atTop (Set.uIcc (0 : ℝ) L0) := by
    simpa only [uIcc_of_le hL0] using planar_jacobian_uniform P G gs ns hg lam hlam hd L0 hL0
  have ht := TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (μ:=volume) (a:=0) (b:=L0)
    (Eventually.of_forall (fun j => (planar_jacobian_continuous P (gs j) (ns j)).continuousOn)) huni
  simp_rw [intervalIntegral.integral_of_le hL0,←integral_Icc_eq_integral_Ioc] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 2] with j hgj
  rw [all_planar_mean_density H T MI hgj L0,integral_div]

end WP.V5.Stage1.PositivePlanar

import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Complete
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The ACTUAL cap series is continuous all the way to x_c, from its already
proved summable critical coefficient majorant. No generic transfer input or
paper endpoint assertion is introduced. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.OrbitalEndpoint
open WP WP.External WP.Task2.CoefficientsWindows Set Filter MeasureTheory
open WP.V5.CoefficientsVolume.PlanarCap WP.RandomGeometry

lemma cap_continuousOn_closedBall (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (hL : 0≤L) :
    ContinuousOn (planarCapSeries P G L) (Metric.closedBall (0 : ℂ) xCritical) := by
  have hc : ContinuousOn (fun z : ℂ=>∑'j : ℕ,capTerm P G L j z)
      (Metric.closedBall (0 : ℂ) xCritical) := by
    apply continuousOn_tsum (u:=fun j=>Real.exp (L/2)*primitivePlanarWeight P (j+2)*xCritical^(j+2))
    · intro j
      unfold capTerm
      fun_prop
    · exact cap_majorant_summable P L xCritical ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩
    · intro j z hz
      exact cap_term_norm_bound P G L L xCritical ⟨hL,le_rfl⟩
        WP.Analysis.xCritical_pos_parameter.le j z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
  have he : planarCapSeries P G L=(fun z : ℂ=>∑'j : ℕ,capTerm P G L j z) :=
    funext (planarCapSeries_eq_tsum P G L)
  rw [he]
  exact hc

lemma cap_real_continuousOn_closed (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L : ℝ) (hL : 0≤L) :
    ContinuousOn (fun x : ℝ=>(planarCapSeries P G L x).re) (Icc (0 : ℝ) xCritical) := by
  have hc : ContinuousOn (fun x : ℝ=>planarCapSeries P G L (x : ℂ)) (Icc (0 : ℝ) xCritical) :=
    (cap_continuousOn_closedBall P G L hL).comp Complex.continuous_ofReal.continuousOn
      (fun x hx=>by simpa only [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
  exact Complex.continuous_re.comp_continuousOn hc

lemma cap_real_hasSum_closed (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L x : ℝ) (hL : 0≤L) (hx : x∈Icc (0 : ℝ) xCritical) :
    HasSum (fun j : ℕ=>capCoefficient P G L j*x^(j+2)) (planarCapSeries P G L x).re := by
  have hz : ‖(x : ℂ)‖≤xCritical := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  have ht (j : ℕ) : (capTerm P G L j (x : ℂ)).re=capCoefficient P G L j*x^(j+2) := by
    unfold capTerm
    rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  have hh := ((cap_summable P G L hL (x : ℂ) hz).hasSum).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply,ht,←planarCapSeries_eq_tsum] using hh

/-- A produced bound for the actual cap INCLUDING its critical endpoint. -/
lemma cap_closed_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) (R : ℝ) :
    ∃M : ℝ,1≤M ∧ ∀x∈Icc (0 : ℝ) xCritical,∀L∈Icc (0 : ℝ) R,
      |(planarCapSeries P G L x).re|≤M := by
  let M0 := ∑'j : ℕ,Real.exp (R/2)*primitivePlanarWeight P (j+2)*xCritical^(j+2)
  have hmajor := cap_majorant_summable P R xCritical ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩
  refine ⟨max 1 M0,le_max_left _ _,?_⟩
  intro x hx L hL
  have hs := cap_real_hasSum_closed P G L x hL.1 hx
  have hn : 0≤(planarCapSeries P G L x).re := by
    rw [←hs.tsum_eq]
    exact tsum_nonneg (fun j=>mul_nonneg (cap_coefficient_nonneg P G L j) (pow_nonneg hx.1 _))
  rw [abs_of_nonneg hn]
  apply le_trans _ (le_max_right _ _)
  change (planarCapSeries P G L x).re≤M0
  rw [←hs.tsum_eq]
  apply hs.summable.tsum_le_tsum _ hmajor
  intro j
  have hz : ‖(x : ℂ)‖≤xCritical := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  have hb := cap_term_norm_bound P G L R xCritical hL WP.Analysis.xCritical_pos_parameter.le j x hz
  simpa only [capTerm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (cap_coefficient_nonneg P G L j),norm_pow,abs_of_nonneg hx.1] using hb

lemma cap_closed_clipped_measurable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (x : ℝ) (hx : x∈Icc (0 : ℝ) xCritical) :
    Measurable (fun L : ℝ=>(planarCapSeries P G (max L 0) x).re) := by
  have hc (j : ℕ) : Measurable (fun L : ℝ=>capCoefficient P G (max L 0) j) := by
    have hm : Measurable (fun L : ℝ=>capLengths j (max L 0)) := by
      apply Measurable.of_eval
      intro i
      unfold capLengths
      split_ifs <;> fun_prop
    have hp (L : ℝ) (i : Fin (j+3)) : 0≤capLengths j (max L 0) i := by
      unfold capLengths
      split_ifs
      · exact le_max_right _ _
      · rfl
    exact (WP.V5.Spectral.RetainedProof.wpVolume_comp_measurable G 0 (j+3)
      (by unfold Stable;omega) _ hm hp).div_const _
  apply measurable_of_tendsto_metrizable
    (f:=fun n L=>∑j∈Finset.range n,capCoefficient P G (max L 0) j*x^(j+2))
  · intro n
    exact Finset.measurable_fun_sum _ (fun j _=>(hc j).mul_const _)
  · apply tendsto_pi_nhds.mpr
    intro L
    exact (cap_real_hasSum_closed P G (max L 0) x (le_max_right _ _) hx).tendsto_sum_nat

end WP.V5.Stage1.OrbitalEndpoint

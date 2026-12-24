import Papers.WP.Proof.HigherOrder.V5SourceActualPrefactors
import Papers.WP.Proof.Analysis.OriginPhaseCircleDecay
import Papers.WP.Proof.Volumes.OriginModelGaussianTail

set_option maxHeartbeats 1700000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma physical_mean_small_implies_position_small (r ν : ℝ)
    (hr : r ∈ Ioo (0:ℝ) xCritical) (hν : ν < Psi r)
    (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) (hxν : Psi x ≤ ν) : x < r := by
  by_contra hn
  have hm := Psi_strictMonoOn.monotoneOn hr hx (le_of_not_gt hn)
  linarith

/-- Ordinary actual origin geometry for the already chosen global source.
There is no second model or independently chosen phase continuation. -/
lemma given_source_origin_geometry (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (rsrc : ℝ) (hrsrc : 0 < rsrc)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hball : Metric.closedBall (0:ℂ) rsrc ⊆ U) :
    ∃ ρ Cs : ℝ, 0 < ρ ∧ ρ < rsrc ∧ ρ < xCritical ∧ 0 < Cs ∧
      Metric.closedBall (0:ℂ) ρ ⊆ U ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ → ‖S z‖ ≤ Cs*‖z‖ ∧ ‖Bc z-1‖ ≤ 1/2 ∧
        1/2 ≤ ‖Bc z‖ ∧ ‖Bc z‖ ≤ 2) ∧
      (∀ x ∈ Icc (0:ℝ) ρ, euler Psi x ≤ 4*x) ∧
      (∀ x ∈ Ioo (0:ℝ) ρ, ∀ θ : ℝ,
        (x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I) ∈ U ∧
        (S ((x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I))-S x).re ≤ -(x/2)*(1-Real.cos θ)) := by
  obtain ⟨hU,_hpre,_hUdisk,hcover,hSa,hBa,_hYa,hS0,hSd,hB0,_hY0,_hbranch,htrace⟩ := hsource
  have hzero : (0:ℂ) ∈ U := by simpa only [Complex.ofReal_zero] using hcover 0 ⟨le_rfl,xCritical_pos_parameter⟩
  obtain ⟨rs,Cs,hrs,hCs,hSbound⟩ := complex_analytic_zero_linear_bound S (hSa 0 hzero) hS0
  have hreal : ∀ᶠ x : ℝ in 𝓝 0, 0 ≤ x → (S x).im=0 := by
    filter_upwards [eventually_lt_nhds xCritical_pos_parameter] with x hx hx0
    rw [(htrace x ⟨hx0,hx⟩).1,Complex.ofReal_im]
  obtain ⟨rc,hrc,hcircle⟩ := origin_phase_circle_decay_of_real_germ S (hSa 0 hzero) hSd hreal
  have hBnear : ∀ᶠ z : ℂ in 𝓝 0, ‖Bc z-1‖ < (1/2:ℝ) := by
    have hc : ContinuousAt (fun z : ℂ => ‖Bc z-1‖) 0 := ((hBa 0 hzero).continuousAt.sub continuousAt_const).norm
    have hz : ‖Bc 0-1‖ < (1/2:ℝ) := by rw [hB0,sub_self,norm_zero];norm_num
    exact hc.tendsto.eventually (eventually_lt_nhds hz)
  obtain ⟨rb,hrb,hBball⟩ := Metric.eventually_nhds_iff.mp hBnear
  obtain ⟨rv,hrv,hrvx,hvar⟩ := eulerPsi_origin_upper
  let ρ : ℝ := min (rsrc/2) (min rs (min (rb/2) (min (rc/2) rv)))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min hrs (lt_min (by positivity) (lt_min (by positivity) hrv)))
  have hρsrc : ρ ≤ rsrc/2 := min_le_left _ _
  have hρs : ρ ≤ rs := (min_le_right _ _).trans (min_le_left _ _)
  have hρb : ρ ≤ rb/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρc : ρ ≤ rc/2 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρv : ρ ≤ rv := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρsrc' : ρ < rsrc := by linarith
  have hρx : ρ < xCritical := hρv.trans_lt hrvx
  have hUρ : Metric.closedBall (0:ℂ) ρ ⊆ U := (Metric.closedBall_subset_closedBall hρsrc'.le).trans hball
  refine ⟨ρ,Cs,hρ,hρsrc',hρx,hCs,hUρ,?_,?_,?_⟩
  · intro z hz
    have hs := (hSbound z (hz.trans hρs)).2
    have hb : ‖Bc z-1‖ ≤ (1/2:ℝ) := (hBball (y := z) (by rw [dist_zero_right];linarith)).le
    have hnorm := near_one_norm_bounds (Bc z) hb
    exact ⟨hs,hb,hnorm.1,hnorm.2.1⟩
  · intro x hx
    exact hvar x ⟨hx.1,hx.2.trans hρv⟩
  · intro x hx θ
    have hz : ‖(x:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)‖ ≤ ρ := by
      rw [norm_mul,Complex.norm_of_nonneg hx.1.le,Complex.norm_exp_ofReal_mul_I,mul_one]
      exact hx.2.le
    exact ⟨hUρ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz),
      hcircle x ⟨hx.1,by linarith [hx.2]⟩ θ⟩

end WP.HigherOrder.V5

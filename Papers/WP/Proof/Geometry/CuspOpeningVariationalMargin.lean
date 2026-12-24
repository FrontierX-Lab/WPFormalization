import Papers.WP.Proof.Geometry.CuspOpeningCutoffConjugacy

/-! Uniform smooth approximation with strict energy slack realizes the
actual O.2 cutoff by a member of a countable trial family and one
rational truncation. The support estimate uses the exact original area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The support of the rationally clamped approximant is contained in
that of the old real cutoff pointwise. Its plateau is the exact old
open neighborhood of the true boundary and its energy fits the strict
original budget. The sequence is on a single physical quotient. -/
theorem original_opening_cutoff_of_uniform_smooth_trials
    (K : Set (OrbitSurface Γ)) (φ : OrbitSurface Γ → ℝ)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (hBoundary : frontier K ⊆ U)
    (hOne : EqOn φ 1 U) (a e : ℝ≥0∞)
    (hArea : OrbitSurface.area Γ (K ∩ Function.support φ) ≤ a)
    (hEnergy : weakEnergy Γ (fun q => (φ q : ℂ)) < e)
    (u : ℕ → OrbitSurface Γ → ℝ) (hCont : ∀ m, Continuous (u m))
    (hDiff : ∀ m, ContDiffOn ℝ 1 (originalRealLift Γ (u m)) upperPlane)
    (hUniform : TendstoUniformly u φ atTop)
    (hEnergyLimit : Tendsto (fun m => weakEnergy Γ (fun q => (u m q : ℂ))) atTop
      (𝓝 (weakEnergy Γ (fun q => (φ q : ℂ))))) :
    ∃ (m : ℕ) (s : ℚ), 0 < (s : ℝ) ∧ (s : ℝ) < 1/2 ∧
      let v := smoothingClamp (s : ℝ) ∘ u m
      Continuous v ∧ LocallyLipschitzOn upperPlane (originalRealLift Γ v) ∧
      (∀ q, v q ∈ Icc (0:ℝ) 1) ∧ EqOn v 1 U ∧
      Function.support v ⊆ Function.support φ ∧
      OrbitSurface.area Γ (K ∩ Function.support v) ≤ a ∧
      weakEnergy Γ (fun q => (v q : ℂ)) ≤ e ∧ HasOpeningCutoff Γ K a e := by
  obtain ⟨e₁,hLower,hUpper⟩ := exists_between hEnergy
  have hTop : e₁ ≠ ⊤ := ne_top_of_lt hUpper
  have hCons : ContinuousAt (fun α : ℝ => (1-2*α)⁻¹^2) 0 := by
    have hc : Continuous (fun α : ℝ => 1-2*α) := by fun_prop
    exact (hc.continuousAt.inv₀ (by norm_num)).pow 2
  have hM : Tendsto (fun α : ℝ => ENNReal.ofReal ((1-2*α)⁻¹^2) * e₁) (𝓝 0) (𝓝 e₁) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hCons.tendsto
    simpa only [Function.comp_def,mul_zero,sub_zero,inv_one,one_pow,ENNReal.ofReal_one,one_mul]
      using ENNReal.Tendsto.mul_const h (Or.inr hTop)
  obtain ⟨δ,hδ,hmargin⟩ := Metric.eventually_nhds_iff.mp (hM.eventually_lt_const hUpper)
  obtain ⟨s,hPos,hs⟩ := exists_rat_btwn (lt_min hδ (by norm_num : (0:ℝ) < 1/2))
  let α : ℝ := s
  have hα : α < 1/2 := hs.trans_le (min_le_right _ _)
  have hαδ : dist α 0 < δ := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hPos]
    exact hs.trans_le (min_le_left _ _)
  obtain ⟨m,hm,hmE⟩ := (((Metric.tendstoUniformly_iff).mp hUniform α hPos).and
    (hEnergyLimit.eventually_lt_const hLower)).exists
  let v := smoothingClamp α ∘ u m
  have hV : Continuous v := (smoothing_clamp_lipschitz α hα).continuous.comp (hCont m)
  have hLip : LocallyLipschitzOn upperPlane (originalRealLift Γ v) := by
    have hc : Convex ℝ upperPlane :=
      convex_halfSpace_gt (ContinuousLinearMap.snd ℝ ℝ ℝ).isLinear 0
    have hSource := (hDiff m).locallyLipschitzOn hc
    intro p hp
    obtain ⟨D,V,hV,hD⟩ := hSource hp
    refine ⟨smoothingClampLip α hα * D, V ∩ upperPlane,
      inter_mem hV self_mem_nhdsWithin, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    have hEq : EqOn (originalRealLift Γ v) (smoothingClamp α ∘ originalRealLift Γ (u m))
        upperPlane := by
      intro z hz
      have hz' : 0 < z.2 := hz
      simp only [originalRealLift,dite_eq_left hz',v,Function.comp_apply]
    rw [hEq hx.2,hEq hy.2]
    exact ((smoothing_clamp_lipschitz α hα).comp_lipschitzOnWith hD).dist_le_mul x hx.1 y hy.1
  have hRange (q : OrbitSurface Γ) : v q ∈ Icc (0:ℝ) 1 := smoothing_clamp_range α _
  have hPlateau : EqOn v 1 U := by
    intro q hq
    have h := hm q
    rw [Real.dist_eq] at h
    have hOld : φ q = 1 := hOne hq
    rw [hOld] at h
    exact smoothing_clamp_one hα (by linarith only [(abs_lt.mp h).2])
  have hSupport : Function.support v ⊆ Function.support φ := by
    intro q hq
    change φ q ≠ 0
    intro hZero
    have h := hm q
    rw [Real.dist_eq,hZero] at h
    exact hq (smoothing_clamp_zero hα (by linarith only [(abs_lt.mp h).1]))
  have hArea' := (measure_mono (inter_subset_inter_right K hSupport)).trans hArea
  have hEnergy' : weakEnergy Γ (fun q => (v q : ℂ)) ≤ e :=
    (smoothed_original_cutoff_form_energy Γ α hPos hα (u m) (hDiff m)).trans
      ((mul_le_mul' le_rfl hmE.le).trans (hmargin hαδ).le)
  exact ⟨m,s,hPos,hα,hV,hLip,hRange,hPlateau,hSupport,hArea',hEnergy',
    v,hV,hLip,hRange,⟨U,hU,hBoundary,hPlateau⟩,hArea',hEnergy'⟩

end WP.V5.CuspOpening

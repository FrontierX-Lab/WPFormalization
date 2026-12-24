import Papers.WP.Proof.HigherOrder.V5GaussianCompactInverse

set_option maxHeartbeats 3000000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

lemma gaussian_normalized_linear_bound_local (A : ℂ × ℂ → ℂ) (Y : ℂ)
    (hA : AnalyticAt ℂ A (Y,0)) (haxis : ∀ᶠ Z : ℂ in 𝓝 Y, A (Z,0)=0)
    (hD : deriv (fun u : ℂ => A (Y,u)) 0=1) :
    ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0), ‖A v‖ ≤ 2*‖v.2‖ := by
  let B : ℂ × ℂ → ℂ := fun v => A (Y+v.1,v.2)
  have hBa : AnalyticAt ℂ B (0,0) := hA.comp_of_eq
    ((analyticAt_const.add analyticAt_fst).prod analyticAt_snd) (by simp)
  have ht : Tendsto (fun Z : ℂ => Y+Z) (𝓝 0) (𝓝 Y) := by
    simpa only [add_zero] using (show ContinuousAt (fun Z : ℂ => Y+Z) 0 by fun_prop).tendsto
  have hBaxis : ∀ᶠ Z : ℂ in 𝓝 0, B (Z,0)=0 := ht.eventually haxis
  let H : ℂ × ℂ → ℂ := parameterDifferenceQuotient B
  have hH : AnalyticAt ℂ H 0 := parameterDifferenceQuotient_analyticAt B hBa
  have hH0 : H (0,0)=1 := by
    change parameterDifferenceQuotient B (0,0)=1
    rw [parameterDifferenceQuotient_axis,fderiv_axis_eq_deriv_slice B 0 hBa]
    simpa only [B,add_zero] using hD
  have hnorm0 : ‖H 0‖ < 2 := by
    change ‖H (0,0)‖ < 2
    rw [hH0,norm_one]
    norm_num
  have hHnorm : ∀ᶠ v : ℂ × ℂ in 𝓝 (0,0), ‖H v‖ < 2 :=
    hH.continuousAt.norm.tendsto.eventually (eventually_lt_nhds hnorm0)
  have hfst : Tendsto (Prod.fst : ℂ × ℂ → ℂ) (𝓝 ((0,0):ℂ × ℂ)) (𝓝 (0:ℂ)) :=
    continuous_fst.continuousAt.tendsto
  have hb : ∀ᶠ v : ℂ × ℂ in 𝓝 (0,0), ‖B v‖ ≤ 2*‖v.2‖ := by
    filter_upwards [parameterDifferenceQuotient_identity B hBa,hfst.eventually hBaxis,hHnorm]
      with v hv hz hn
    rw [hz,sub_zero] at hv
    rw [hv,norm_mul]
    exact (mul_le_mul_of_nonneg_left hn.le (norm_nonneg v.2)).trans_eq (mul_comm _ _)
  have hback : Tendsto (fun v : ℂ × ℂ => (v.1-Y,v.2)) (𝓝 (Y,0)) (𝓝 ((0,0):ℂ × ℂ)) := by
    have hc : ContinuousAt (fun v : ℂ × ℂ => (v.1-Y,v.2)) (Y,0) := by fun_prop
    simpa only [sub_self] using hc.tendsto
  filter_upwards [hback.eventually hb] with v hv
  simpa only [B,add_sub_cancel,Prod.mk.eta] using hv

/-- A simultaneous geometric radius for a normalized map and its already
constructed inverse. The factor2 follows from their actual axis derivatives. -/
lemma gaussian_compact_pair_linear_bounds (a b : ℝ) (G : Set ℂ) (hG : IsOpen G)
    (hcover : ∀ Y ∈ Icc a b, (Y:ℂ) ∈ G) (R : ℝ) (hR : 0 < R)
    (A B : ℂ × ℂ → ℂ)
    (hA : AnalyticOnNhd ℂ A (G ×ˢ Metric.ball 0 R))
    (hB : AnalyticOnNhd ℂ B (G ×ˢ Metric.ball 0 R))
    (haxis : ∀ Y ∈ G, A (Y,0)=0 ∧ deriv (fun u : ℂ => A (Y,u)) 0=1 ∧
      B (Y,0)=0 ∧ deriv (fun u : ℂ => B (Y,u)) 0=1) :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧
      (∀ Y ∈ Icc a b, (Y:ℂ) ∈ V) ∧ V ⊆ G ∧ ∃ r : ℝ, 0 < r ∧
      ∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
        u ∈ Metric.ball (0:ℂ) R ∧ ‖A (Y,u)‖ ≤ 2*‖u‖ ∧ ‖B (Y,u)‖ ≤ 2*‖u‖ := by
  let K : Set ℂ := Complex.ofReal '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hp (Y : ℂ) (hY : Y ∈ K) : ∀ᶠ v : ℂ × ℂ in 𝓝 (Y,0),
      v.1 ∈ G ∧ v.2 ∈ Metric.ball (0:ℂ) R ∧ ‖A v‖ ≤ 2*‖v.2‖ ∧ ‖B v‖ ≤ 2*‖v.2‖ := by
    obtain ⟨t,ht,rfl⟩ := hY
    have htG := hcover t ht
    have hmem : ((t:ℂ),(0:ℂ)) ∈ G ×ˢ Metric.ball 0 R := ⟨htG,Metric.mem_ball_self hR⟩
    have haxisA : ∀ᶠ Y : ℂ in 𝓝 (t:ℂ), A (Y,0)=0 := by
      filter_upwards [hG.mem_nhds htG] with Y hY;exact (haxis Y hY).1
    have haxisB : ∀ᶠ Y : ℂ in 𝓝 (t:ℂ), B (Y,0)=0 := by
      filter_upwards [hG.mem_nhds htG] with Y hY;exact (haxis Y hY).2.2.1
    have hbA := gaussian_normalized_linear_bound_local A t (hA (t,0) hmem) haxisA (haxis t htG).2.1
    have hbB := gaussian_normalized_linear_bound_local B t (hB (t,0) hmem) haxisB (haxis t htG).2.2.2
    filter_upwards [(hG.prod Metric.isOpen_ball).mem_nhds hmem,hbA,hbB] with v hv h1 h2
    exact ⟨hv.1,hv.2,h1,h2⟩
  obtain ⟨U,hU,hKU,r,hr,hprop⟩ := compact_axis_uniform_neighborhood K hK
    (fun v => v.1 ∈ G ∧ v.2 ∈ Metric.ball (0:ℂ) R ∧ ‖A v‖ ≤ 2*‖v.2‖ ∧ ‖B v‖ ≤ 2*‖v.2‖) hp
  obtain ⟨V,hV,hconv,hcoverV,hVU⟩ := gaussian_convex_segment_neighborhood a b U hU
    (fun Y hY => hKU ⟨Y,hY,rfl⟩)
  refine ⟨V,hV,hconv,hcoverV,?_,r,hr,?_⟩
  · intro Y hY
    exact (hprop Y (hVU hY) 0 (by simpa using hr)).1
  · intro Y hY u hu
    exact (hprop Y (hVU hY) u (by simpa only [Metric.mem_ball,dist_zero_right] using hu)).2

end WP.HigherOrder.V5

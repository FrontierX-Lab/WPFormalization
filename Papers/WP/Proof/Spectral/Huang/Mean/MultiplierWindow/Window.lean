import Papers.WP.Proof.Spectral.Huang.Mean.MultiplierWindow.Kernel

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MultiplierWindow
open Set MeasureTheory Real Filter
open scoped _root_.Topology
open CriticalMeanProof

lemma exceptional_test_product_bound (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ x : ℝ, |x*ξ x| ≤ F := by
  have hc : Continuous (fun x : ℝ => x*ξ x) := continuous_id.mul hξ.1.continuous
  have hcs : HasCompactSupport (fun x : ℝ => x*ξ x) := hξ.2.1.mul_left
  obtain ⟨F,hF⟩ := hcs.exists_bound_of_continuous hc
  refine ⟨F, (by simpa using hF 0), ?_⟩
  intro x
  simpa only [Real.norm_eq_abs] using hF x

lemma exceptional_test_zero_near_edge (b : HuangBump) (ξ : ℝ → ℝ)
    (hξ : ExceptionalTest ξ) :
    ∃ ε : ℝ, 0<ε ∧ ε<1/4 ∧
      ∀ ell : ℝ, 0<ell → ell<1/4 →
        1/4-ε<ell → exceptionalMultiplier b ell*ξ (exceptionalMultiplier b ell)=0 := by
  have hn : (1 : ℝ) ∉ tsupport ξ := by
    intro h
    have hlt := hξ.2.2 h
    exact (lt_irrefl (1 : ℝ)) hlt
  have hzero : ξ =ᶠ[𝓝 (1 : ℝ)] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hn
  have ht : Tendsto (exceptionalMultiplier b) (𝓝 (1/4 : ℝ)) (𝓝 1) := by
    simpa only [multiplier_at_edge b] using (multiplier_continuous b).tendsto (1/4)
  have hz : ∀ᶠ ell in 𝓝 (1/4 : ℝ), ξ (exceptionalMultiplier b ell)=0 :=
    hzero.comp_tendsto ht
  obtain ⟨δ,hδ,hδzero⟩ := Metric.eventually_nhds_iff.mp hz
  let ε : ℝ := min (δ/2) (1/8)
  have hε : 0<ε := lt_min (by positivity) (by norm_num)
  have hεq : ε<1/4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨ε,hε,hεq,?_⟩
  intro ell _hell hellq hell
  have hεsmall : ε ≤ δ/2 := min_le_left _ _
  have hd : dist ell (1/4) < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  rw [hδzero hd, mul_zero]

/-- Exact complete scalar window used by the original critical-mean proof.
The zero function and arbitrary compact supports in (1,infinity) are included. -/
theorem multiplier_test_window_proved (b : HuangBump) (ξ : ℝ → ℝ)
    (hξ : ExceptionalTest ξ) :
    ∃ ε F : ℝ, 0<ε ∧ ε<1/4 ∧ 0≤F ∧
      (∀ x : ℝ, |x*ξ x| ≤ F) ∧
      ∀ ell : ℝ, 0<ell → ell<1/4 →
        exceptionalMultiplier b ell ∈ Icc 0 (huangMultiplierA b) ∧
        (1/4-ε<ell → exceptionalMultiplier b ell*ξ (exceptionalMultiplier b ell)=0) := by
  obtain ⟨ε,hε,hεq,hzero⟩ := exceptional_test_zero_near_edge b ξ hξ
  obtain ⟨F,hF,hbound⟩ := exceptional_test_product_bound ξ hξ
  exact ⟨ε,F,hε,hεq,hF,hbound,fun ell hell hellq =>
    ⟨multiplier_range b ell hell,hzero ell hell hellq⟩⟩

end WP.V5.Spectral.MultiplierWindow

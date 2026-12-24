import Papers.WP.Proof.Spectral.V5NumericalDefinitions

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMovingNumerics
open WP.V5.Task2.CriticalMoving Real Filter
open scoped Topology

/-- Exact original numerical K.17 head, with the same scale/radii and both
limits. No spectral, support-area, or trace conclusion is a premise. -/
theorem edge_radius_numerical_proved (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*log g) atTop atTop) :
    Tendsto (fun g => edgeGoodRadius g (cuspScale g (n g))/log g) atTop (𝓝 0) ∧
    Tendsto (fun g => cuspScale g (n g)*edgeRadius g (cuspScale g (n g)))
      atTop atTop := by
  let x : ℕ → ℝ := fun g => cuspScale g (n g)*log g
  have hx : Tendsto x atTop atTop := hlog
  have hsqrt : Tendsto (fun g => sqrt (x g)) atTop atTop := tendsto_sqrt_atTop.comp hx
  have hlogs : Tendsto (fun g : ℕ => log (g : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hxi := tendsto_inv_atTop_zero.comp hx
  have hsi := tendsto_inv_atTop_zero.comp hsqrt
  have hli := tendsto_inv_atTop_zero.comp hlogs
  have hsum : Tendsto (fun g => 3*(x g)⁻¹+(sqrt (x g))⁻¹+(log (g : ℝ))⁻¹)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using ((hxi.const_mul 3).add hsi).add hli
  have hcsmall : ∀ᶠ g in atTop, cuspScale g (n g) < (1 : ℝ) :=
    hc.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have heq : (fun g => edgeGoodRadius g (cuspScale g (n g))/log g) =ᶠ[atTop]
      (fun g => 3*(x g)⁻¹+(sqrt (x g))⁻¹+(log (g : ℝ))⁻¹) := by
    filter_upwards [hx.eventually (eventually_gt_atTop (0 : ℝ)),
      hlogs.eventually (eventually_gt_atTop (0 : ℝ)),hcsmall] with g hg hl _hsmall
    have hcne : cuspScale g (n g) ≠ 0 := by
      intro h
      simp only [x,h,zero_mul,lt_self_iff_false] at hg
    change ((2+sqrt (cuspScale g (n g)*log g))/cuspScale g (n g)+
      (cuspScale g (n g))⁻¹+1)/log g =
      3*(cuspScale g (n g)*log g)⁻¹+
        (sqrt (cuspScale g (n g)*log g))⁻¹+(log (g : ℝ))⁻¹
    rw [←sqrt_div_self (x := cuspScale g (n g)*log g)]
    field_simp [hcne,hl.ne']
    ring
  have hplus : Tendsto (fun g => 2+sqrt (x g)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hsqrt.eventually (eventually_ge_atTop b)] with g hg
    linarith
  have heq₂ : (fun g => cuspScale g (n g)*edgeRadius g (cuspScale g (n g))) =ᶠ[atTop]
      (fun g => 2+sqrt (x g)) := by
    filter_upwards [hx.eventually (eventually_gt_atTop (0 : ℝ))] with g hg
    have hcne : cuspScale g (n g) ≠ 0 := by
      intro h
      simp only [x,h,zero_mul,lt_self_iff_false] at hg
    dsimp [edgeRadius,x]
    field_simp [hcne]
  exact ⟨(tendsto_congr' heq).mpr hsum,(tendsto_congr' heq₂).mpr hplus⟩

end WP.V5.Stage1.CriticalMovingNumerics

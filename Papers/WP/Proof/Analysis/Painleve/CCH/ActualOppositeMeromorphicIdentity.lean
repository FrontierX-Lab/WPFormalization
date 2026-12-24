import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOppositeStableTail

/-! Normal-form identity transports the opposite-family real germ through
the genuine connected lower bridge. Analyticity of the upper function on
this bridge is a consequence, not a hypothesis. -/
noncomputable section
namespace WP.Analysis.PainleveActualTwoSector
open Set Filter Complex
open WP.External.PainleveAnalytic
open PainleveBorel PainleveCCHActual PainleveSectorStable PainleveNativeActual
open scoped Topology BoundedContinuousFunction

lemma lower_bridge_coordinate_slit {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ bridgeDomain .lower R) : z / (PainleveNativeActual.action : ℂ) ∈ slitPlane :=
  nativeDomain_coordinate_slit .lower (by positivity) hR
    (bridgeDomain_subset_nativeDomain .lower hR le_rfl hz)

lemma actual_upper_germ_of_real_tail {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ)
    (ga : AnalyticOnNhd ℂ g (bridgeDomain .lower R))
    (K : ℝ) (heq : ∀ t : ℝ, K ≤ t → actualNativeSolution .upper (t : ℂ) = g (t : ℂ)) :
    ∃ a : ℝ, (a : ℂ) ∈ bridgeDomain .lower R ∧
      actualNativeSolution .upper =ᶠ[𝓝 (a : ℂ)] g := by
  obtain ⟨H, hH, hu⟩ := (actualNativeSolution_nativeSmall .upper).analytic (Real.pi / 8)
    (by positivity) (by linarith [Real.pi_pos])
  let a := max K (max R H) + 1
  have haK : K < a := by dsimp [a]; linarith [le_max_left K (max R H)]
  have haR : R < a := by
    have := (le_max_left R H).trans (le_max_right K (max R H))
    dsimp [a]; linarith
  have haH : H < a := by
    have := (le_max_right R H).trans (le_max_right K (max R H))
    dsimp [a]; linarith
  have hmem := positiveReal_mem_bridgeDomain .lower hR haR
  have hau := hu _ (bridgeDomain_subset_nativeDomain .upper hH le_rfl
    (positiveReal_mem_bridgeDomain .upper hH haH))
  have hreal : ∀ᶠ t : ℝ in 𝓝 a, actualNativeSolution .upper (t : ℂ) = g (t : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds haK] with t ht
    exact heq t ht.le
  have hcast : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_compl_iff, mem_singleton_iff] at ht ⊢
    exact_mod_cast ht
  exact ⟨a, hmem, (hau.frequently_eq_iff_eventually_eq (ga _ hmem)).mp
    (hcast.frequently (hreal.filter_mono nhdsWithin_le_nhds).frequently)⟩

/-- The reconstructed candidate agrees with the very same global upper PI
function. The normal-form identity retains its prescribed pole values. -/
theorem actual_upper_pi_lower_bridge {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ)
    (ga : AnalyticOnNhd ℂ g (bridgeDomain .lower R))
    (K : ℝ) (heq : ∀ t : ℝ, K ≤ t → actualNativeSolution .upper (t : ℂ) = g (t : ℂ)) :
    EqOn (fun x => actualNativePI .upper (coordinate x))
      (fun x => (g x + 1 - 4 / (25 * x ^ 2)) * fifthRoot x ^ 2)
      (bridgeDomain .lower R) := by
  obtain ⟨a, ham, hag⟩ := actual_upper_germ_of_real_tail hR g ga K heq
  have hf : MeromorphicNFOn (fun x => actualNativePI .upper (coordinate x))
      (bridgeDomain .lower R) := by
    intro x hx
    have hs := lower_bridge_coordinate_slit hR hx
    exact (meromorphicNFAt_comp_iff_of_deriv_ne_zero (coordinate_analyticAt x hs)
      (coordinate_deriv_ne_zero x (slit_input_ne_zero hs) hs)).mpr
        (actualNativePI_meromorphic .upper (mem_univ _))
  have hg : MeromorphicNFOn
      (fun x => (g x + 1 - 4 / (25 * x ^ 2)) * fifthRoot x ^ 2)
      (bridgeDomain .lower R) := by
    intro x hx
    have hs := lower_bridge_coordinate_slit hR hx
    apply AnalyticAt.meromorphicNFAt
    apply AnalyticAt.mul _ ((fifthRoot_analyticAt x hs).pow 2)
    apply AnalyticAt.sub ((ga x hx).add analyticAt_const)
    exact analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (slit_input_ne_zero hs)))
  have hnear : (fun x => actualNativePI .upper (coordinate x)) =ᶠ[𝓝 (a : ℂ)]
      (fun x => (g x + 1 - 4 / (25 * x ^ 2)) * fifthRoot x ^ 2) := by
    filter_upwards [hag] with x hx
    rw [← nativeTransform_reconstruct (actualNativePI .upper) x]
    change (actualNativeSolution .upper x + 1 - 4 / (25 * x ^ 2)) * fifthRoot x ^ 2 = _
    rw [hx]
  exact MeromorphicContinuation.eqOn_of_germ hf hg (bridgeDomain_preconnected .lower hR) ham hnear

theorem actual_upper_eq_on_lower_bridge {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ)
    (ga : AnalyticOnNhd ℂ g (bridgeDomain .lower R))
    (K : ℝ) (heq : ∀ t : ℝ, K ≤ t → actualNativeSolution .upper (t : ℂ) = g (t : ℂ)) :
    EqOn (actualNativeSolution .upper) g (bridgeDomain .lower R) := by
  have hp := actual_upper_pi_lower_bridge hR g ga K heq
  intro x hx
  change actualNativePI .upper (coordinate x) / fifthRoot x ^ 2 - 1 +
    4 / (25 * x ^ 2) = g x
  have hpx := hp hx
  dsimp only at hpx
  rw [hpx]
  field_simp [fifthRoot_ne_zero x]
  ring

end WP.Analysis.PainleveActualTwoSector

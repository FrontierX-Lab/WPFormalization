import Papers.WP.Proof.Analysis.StationaryAnalytic
import Papers.WP.Proof.Analysis.RealAnalyticComplexGerm

noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

/-- The original first-root infimum agrees with the actual stationary root
on the open parameter domain, including its negative side at zero. -/
lemma first_root_eq_stationary_on_open_domain (Y : ℝ) (hY : Y ∈ WP.Analysis.stationaryParameterDomain) :
    WP.r Y = 2*(WP.T Y-Y) := by
  have hT := WP.Analysis.T_root_on_stationaryParameterDomain Y hY
  have hYT : Y < WP.T Y := hY.1.trans hT.1.1
  let R := 2*(WP.T Y-Y)
  have hR : 0 < R := by dsimp [R];linarith
  have hzero : WP.K Y (R:ℂ) = 0 := by
    have hz := WP.Analysis.stationaryQ_zero_of_real_zero Y (WP.T Y) hT.2
    rw [WP.Analysis.stationaryQ_eq_K] at hz
    simpa only [R,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sub] using hz
  have hanti : StrictAntiOn (fun z : ℝ => (WP.K Y z).re) (Icc 0 R) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (Complex.continuous_re.comp ((WP.K_differentiable Y).continuous.comp Complex.continuous_ofReal)).continuousOn
    intro z hz
    have hzI : z ∈ Icc 0 R := interior_subset hz
    change deriv (fun z : ℝ => (WP.K Y z).re) z < 0
    rw [((WP.K_differentiable Y z).hasDerivAt.real_of_complex).deriv]
    exact WP.Analysis.K_deriv_re_neg_before Y z hzI.1 (by dsimp [R] at hzI;linarith [hT.1.2,hzI.2])
  let S := {z : ℝ | 0 < z ∧ WP.K Y z = 0}
  have hmem : R ∈ S := ⟨hR,hzero⟩
  have hlower : ∀ z ∈ S, R ≤ z := by
    intro z hz
    by_contra h
    have hzR : z < R := lt_of_not_ge h
    have hc := hanti ⟨hz.1.le,hzR.le⟩ ⟨hR.le,le_rfl⟩ hzR
    change (WP.K Y (R:ℂ)).re < (WP.K Y (z:ℂ)).re at hc
    rw [hzero,hz.2,Complex.zero_re] at hc
    exact (lt_irrefl 0) hc
  change sInf S = R
  exact le_antisymm (csInf_le ⟨R,hlower⟩ hmem) (le_csInf ⟨R,hmem⟩ hlower)

lemma first_root_real_analytic_on_open_domain (Y : ℝ)
    (hY : Y ∈ WP.Analysis.stationaryParameterDomain) : AnalyticAt ℝ WP.r Y := by
  have ht := WP.Analysis.T_analyticAt_on_stationaryParameterDomain Y hY
  have hbase : AnalyticAt ℝ (fun y : ℝ => 2*(WP.T y-y)) Y :=
    analyticAt_const.mul (ht.sub analyticAt_id)
  apply hbase.congr
  filter_upwards [WP.Analysis.stationaryParameterDomain_isOpen.mem_nhds hY] with y hy
  exact (first_root_eq_stationary_on_open_domain y hy).symm

lemma first_root_two_sided_complex_germ (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) WP.y₀) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R (Y:ℂ) ∧
      (fun t : ℝ => R (t:ℂ)) =ᶠ[𝓝 Y] (fun t => (WP.r t:ℂ)) := by
  exact WP.Analysis.realAnalyticAt_complex_germ WP.r Y
    (first_root_real_analytic_on_open_domain Y (WP.Analysis.stationaryParameterDomain_contains Y hY))

end WP.Analysis.V5

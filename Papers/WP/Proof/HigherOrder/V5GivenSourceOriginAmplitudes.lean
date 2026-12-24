import Papers.WP.Proof.HigherOrder.V5ActualSourceFiniteModel
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.PoissonGevreyFamilyDefinitions

set_option maxHeartbeats 1400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma given_source_origin_amplitudes (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (C B : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L C B)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < xCritical ∧ Metric.closedBall (0:ℂ) ρ ⊆ U ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ → Yc z = PositiveConvolution.planarInverse P z) ∧
      (∀ j, AnalyticOnNhd ℂ (originMarkedAmplitude P p j Bc L) (Metric.ball 0 ρ)) ∧
      (∀ j z, ‖z‖ ≤ ρ → ‖originMarkedAmplitude P p j Bc L z‖ ≤ (2*C)*B^j*(j.factorial:ℝ)) ∧
      (∀ j t, t ∈ Icc (0:ℝ) ρ → originMarkedAmplitude P p j Bc L t =
        ((extractionB p t*markedCoefficient P p j (inverseY t):ℝ):ℂ)) := by
  have hEq := ordinary_source_inverse_eq_actual P p Ω U S Bc Yc hsource
  obtain ⟨_hΩ,_hcover,_hC,_hB,hLa,_hL0,hLr,hLb⟩ := hfamily
  obtain ⟨hU,_hpre,hUdisk,hcover,_hSa,hBca,_hYa,_hS0,_hSd,hBc0,_hY0,hbranch,htrace⟩ := hsource
  have h0 : (0:ℂ) ∈ U := by
    simpa only [Complex.ofReal_zero] using hcover 0 ⟨le_rfl,WP.Analysis.xCritical_pos_parameter⟩
  have hBn : ∀ᶠ z : ℂ in 𝓝 0, ‖Bc z‖ < 2 :=
    (hBca 0 h0).continuousAt.norm.tendsto.eventually (eventually_lt_nhds (by rw [hBc0,norm_one];norm_num))
  have hUn : ∀ᶠ z : ℂ in 𝓝 0, z ∈ U := hU.mem_nhds h0
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp (hUn.and hBn)
  let ρ : ℝ := min (r/2) (xCritical/2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos WP.Analysis.xCritical_pos_parameter)
  have hρr : ρ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hρx : ρ < xCritical := (min_le_right _ _).trans_lt (half_lt_self WP.Analysis.xCritical_pos_parameter)
  have hlocal (z : ℂ) (hz : ‖z‖ ≤ ρ) : z ∈ U ∧ ‖Bc z‖ ≤ 2 := by
    have he := hball (y := z) (by rw [dist_zero_right];exact hz.trans_lt hρr)
    exact ⟨he.1,he.2.le⟩
  refine ⟨ρ,hρ,hρx,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact (hlocal z (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)).1
  · intro z hz
    exact hEq (hlocal z hz).1
  · intro j z hz
    have hn : ‖z‖ ≤ ρ := (show ‖z‖ < ρ by simpa only [Metric.mem_ball,dist_zero_right] using hz).le
    have hloc := hlocal z hn
    have himage : PositiveConvolution.planarInverse P z ∈ Ω := by
      rw [←hEq hloc.1]
      exact (hbranch z hloc.1).1
    exact (hBca z hloc.1).mul ((hLa j _ himage).comp (PositiveConvolution.planarInverse_analyticAt P z
      (hn.trans_lt hρx)))
  · intro j z hz
    have hloc := hlocal z hz
    have himage : PositiveConvolution.planarInverse P z ∈ Ω := by
      rw [←hEq hloc.1]
      exact (hbranch z hloc.1).1
    unfold originMarkedAmplitude
    rw [norm_mul]
    exact (mul_le_mul hloc.2 (hLb j _ himage) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  · intro j t ht
    have hti : t ∈ Ico (0:ℝ) xCritical := ⟨ht.1,ht.2.trans_lt hρx⟩
    have hY := (inverseY_branch t hti).1
    unfold originMarkedAmplitude
    rw [(htrace t hti).2.1,PositiveConvolution.planarInverse_ofReal P t hti,hLr j _ ⟨hY.1,hY.2.le⟩,
      Complex.ofReal_mul]

end WP.HigherOrder.V5

import Papers.WP.Proof.HigherOrder.V5SlitGevreyWindow

set_option maxHeartbeats 1700000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis WP.Analysis.V5
open scoped Topology

/-- The already proved slit estimate selects one linear-genus Fourier window.
Its inputs are analytic functions and their true real perturbation, not a
postulated complex comparison result. -/
lemma linear_source_slit_window (c D Cε a0 η : ℝ)
    (hc : 0 < c) (hD : 0 < D) (hCε : 0 < Cε) (ha0 : 0 < a0) (hη : 0 < η) :
    ∃ τ b C H : ℝ, 0 < τ ∧ 0 < b ∧ 0 < C ∧ 0 < H ∧
      ∀ h : ℝ, H ≤ h → ∀ k : ℝ, η*h ≤ k →
        let m := min h k
        let T := τ*Real.sqrt h
        0 < h ∧ 2*Cε*Real.exp (-a0*h) ≤ 1/2 ∧ 16*T < c*Real.sqrt m ∧
        ∀ F M : ℂ → ℂ,
          AnalyticOnNhd ℂ F (Metric.ball 0 (c*Real.sqrt m)) →
          AnalyticOnNhd ℂ M (Metric.ball 0 (c*Real.sqrt m)) →
          (∀ w : ℂ, ‖w‖ ≤ c*Real.sqrt m → ‖M w‖ ≤ 4*Real.exp (D*‖w‖^2+D*‖w‖)) →
          (∀ w : ℂ, ‖w‖ < c*Real.sqrt m → ‖F w‖ ≤ ‖F (w.re:ℂ)‖) →
          ∀ e0 : ℂ, ‖e0‖ ≤ 2*Cε*Real.exp (-a0*h) →
          (∀ u : ℝ, |u| < c*Real.sqrt m → ∃ e : ℂ,
            ‖e‖ ≤ 2*Cε*Real.exp (-a0*h) ∧ F u = M u*((1+e)/(1+e0))) →
          ∀ w : ℂ, ‖w‖ ≤ T → ‖F w-M w‖ ≤ C*Real.exp (-b*h) := by
  let R : ℝ := c*Real.sqrt (min 1 η)
  have hmin : 0 < min (1:ℝ) η := lt_min zero_lt_one hη
  have hR : 0 < R := mul_pos hc (Real.sqrt_pos.mpr hmin)
  let DG : ℝ := 4*Real.exp D
  have hDG : 0 < DG := by dsimp only [DG];positivity
  obtain ⟨τ,b,C,H,hτ,hb,hC,hH,hwindow⟩ :=
    slit_gevrey_one_window_constants R DG (2*D) Cε a0 hR hDG (by positivity) hCε ha0
  refine ⟨τ,b,C,H,hτ,hb,hC,hH,?_⟩
  intro h hh k hk
  dsimp only
  have hw := hwindow h hh
  have hhp := hw.1
  have hml : min 1 η*h ≤ min h k := by
    apply le_min
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hhp.le).trans_eq (one_mul h)
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hhp.le).trans hk
  have hrad : R*Real.sqrt h ≤ c*Real.sqrt (min h k) := by
    dsimp only [R]
    rw [mul_assoc,←Real.sqrt_mul hmin.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hml) hc.le
  have h16 : 16*(τ*Real.sqrt h) < c*Real.sqrt (min h k) := hw.2.2.1.trans_le hrad
  refine ⟨hhp,hw.2.1,h16,?_⟩
  intro F M hFa hMa hMb hpos e0 he0 hreal w hwt
  let T : ℝ := τ*Real.sqrt h
  let ε : ℝ := 2*Cε*Real.exp (-a0*h)
  let G : ℝ := DG*Real.exp ((2*D)*(16*T)^2)
  have hT : 0 < T := mul_pos hτ (Real.sqrt_pos.mpr hhp)
  have hε : 0 < ε := by dsimp only [ε];positivity
  have hG : 0 < G := by dsimp only [G];positivity
  have hMb' (z : ℂ) (hz : ‖z‖ < 16*T) : ‖M z‖ ≤ G := by
    have hzr : ‖z‖ ≤ c*Real.sqrt (min h k) := hz.le.trans h16.le
    apply (hMb z hzr).trans
    have hlin : D*‖z‖^2+D*‖z‖ ≤ D+(2*D)*(16*T)^2 := by
      have hpoly : ‖z‖ ≤ 1+‖z‖^2 := by nlinarith [sq_nonneg (‖z‖-1/2)]
      have hsq : ‖z‖^2 ≤ (16*T)^2 := pow_le_pow_left₀ (norm_nonneg z) hz.le 2
      nlinarith [mul_le_mul_of_nonneg_left hpoly hD.le,mul_le_mul_of_nonneg_left hsq hD.le]
    have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlin) (by norm_num : (0:ℝ)≤4)
    simpa only [G,DG,Real.exp_add,mul_assoc] using he
  have hsub : Metric.ball (0:ℂ) (16*T) ⊆ Metric.ball 0 (c*Real.sqrt (min h k)) :=
    Metric.ball_subset_ball h16.le
  have hbnd := centered_slit_comparison F M T G ε hT hG hε hw.2.1
    (hFa.mono hsub) (hMa.mono hsub) hMb'
    (fun z hz => hpos z (hz.trans h16)) e0 he0
    (fun u hu => hreal u (hu.trans h16)) w (by dsimp only [T] at *;nlinarith)
  exact hbnd.trans hw.2.2.2

end WP.HigherOrder.V5

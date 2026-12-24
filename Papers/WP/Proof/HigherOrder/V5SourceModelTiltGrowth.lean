import Papers.WP.Proof.HigherOrder.V5SourceCenteredAlgebra

set_option maxHeartbeats 1600000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

lemma source_centered_analytic_on_closed_tilt (F : ℂ → ℂ) (U : Set ℂ)
    (hF : AnalyticOnNhd ℂ F U) (x σ r : ℝ) (k : ℕ)
    (hmap : ∀ w : ℂ, ‖w‖ ≤ r → (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U) :
    AnalyticOnNhd ℂ (sourceCentered F x σ k) (Metric.closedBall 0 r) := by
  intro w hw
  have hn : ‖w‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
  have ha : AnalyticAt ℂ (fun z : ℂ => F ((x:ℂ)*Complex.exp (z/(σ:ℂ)))) w :=
    (hF _ (hmap w hn)).comp (f := fun z : ℂ => (x:ℂ)*Complex.exp (z/(σ:ℂ))) (by fun_prop)
  unfold sourceCentered
  exact ((by fun_prop : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-(k:ℂ)*z/(σ:ℂ))) w).mul ha).div_const

lemma source_centered_marked_analytic_on_closed_tilt (P : PsiTheory) (g p k : ℕ)
    (U : Set ℂ) (hU : U ⊆ Metric.ball (0:ℂ) xCritical)
    (x σ r : ℝ)
    (hmap : ∀ w : ℂ, ‖w‖ ≤ r → (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U) :
    AnalyticOnNhd ℂ (sourceCentered (sourceMarkedFunction P g p) x σ k)
      (Metric.closedBall 0 r) := by
  apply source_centered_analytic_on_closed_tilt _ U _ x σ r k hmap
  intro z hz
  exact marked_generating_analytic_disk P g p z (hU hz)

lemma source_centered_model_growth (_P : PsiTheory) (g p k : ℕ) (hs : Stable g p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (κ x σ r D : ℝ)
    (_hh : 0 < (complexity g p:ℝ)) (_hD : 0 ≤ D)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hx : x ∈ Ioo (0:ℝ) xCritical)
    (hsaddle : (k:ℝ) = (complexity g p:ℝ)*Psi x)
    (hP : ∀ z ∈ Ω,
      1/2 ≤ ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ z‖ ∧
      ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ z‖ ≤ 2)
    (hmap : ∀ w : ℂ, ‖w‖ ≤ r → (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U)
    (hphase : ∀ w : ℂ, ‖w‖ ≤ r →
      (complexity g p:ℝ)*‖S ((x:ℂ)*Complex.exp (w/(σ:ℂ)))-S x-(Psi x:ℂ)*w/(σ:ℂ)‖ ≤ D*‖w‖^2 ∧
      ‖Bc ((x:ℂ)*Complex.exp (w/(σ:ℂ)))/Bc x‖ ≤ Real.exp (D*‖w‖)) :
    ∀ w : ℂ, ‖w‖ ≤ r →
      ‖sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k w‖ ≤
        4*Real.exp (D*‖w‖^2+D*‖w‖) := by
  obtain ⟨_hU,_hpre,_hUdisk,hcover,_hSa,_hBa,_hYa,_hS0,_hSd,_hB0,_hY0,hbranch,_htrace⟩ := hsource
  have hxU : (x:ℂ) ∈ U := hcover x ⟨hx.1.le,hx.2⟩
  have hPx := hP (Yc x) (hbranch _ hxU).1
  have hPpos : 0 < ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc x)‖ := by linarith [hPx.1]
  have hbase : (markedModel g p 0/Real.pi:ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_div] using Complex.ofReal_ne_zero.mpr (div_pos (markedModel_pos_parameter g p hs 0 ⟨le_rfl,y₀_pos⟩) Real.pi_pos).ne'
  intro w hw
  have hPw := hP (Yc ((x:ℂ)*Complex.exp (w/(σ:ℂ)))) (hbranch _ (hmap w hw)).1
  have hratio : ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊
      (Yc ((x:ℂ)*Complex.exp (w/(σ:ℂ))))/
      finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ (Yc x)‖ ≤ 4 := by
    rw [norm_div]
    apply (div_le_iff₀ hPpos).mpr
    linarith [hPw.2,hPx.1]
  have hph := hphase w hw
  have he : ‖Complex.exp ((complexity g p:ℂ)*(S ((x:ℂ)*Complex.exp (w/(σ:ℂ)))-S x-
      (Psi x:ℂ)*w/(σ:ℂ)))‖ ≤ Real.exp (D*‖w‖^2) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,Complex.norm_natCast]
    exact hph.1
  rw [source_centered_model_formula g p k L S Bc Yc κ x σ w hbase (hbranch _ hxU).2.2
    (norm_pos_iff.mp hPpos) hsaddle,norm_mul,norm_mul]
  calc
    _ ≤ (Real.exp (D*‖w‖^2)*Real.exp (D*‖w‖))*4 :=
      mul_le_mul (mul_le_mul he hph.2 (norm_nonneg _) (Real.exp_pos _).le)
        hratio (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = 4*Real.exp (D*‖w‖^2+D*‖w‖) := by rw [Real.exp_add];ring

end WP.HigherOrder.V5

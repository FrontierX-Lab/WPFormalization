import Papers.WP.Proof.HigherOrder.V5SourceTrueTiltGrowth
import Papers.WP.Proof.HigherOrder.V5SourceLinearSlitWindow

set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.Analysis WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

/-- A consumer of the actual real optimal-truncation lemma and actual source
branch domain. The final source producer must supply both earlier conclusions. -/
lemma given_source_joint_tilt_comparison (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ)
    (κ a0 Cr Hr cU η : ℝ) (ha0 : 0 < a0) (hCr : 0 < Cr) (hcU : 0 < cU) (hη : 0 < η)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hmap : ∀ h : ℝ, 1 ≤ h → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let M := min h (h*Psi x)
      let σ := Real.sqrt (h*euler Psi x)
      ∀ w : ℂ, ‖w‖ ≤ cU*Real.sqrt M →
        (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧ x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical)
    (hnative : ∀ g : ℕ, Hr ≤ (complexity g p:ℝ) →
      (∀ z ∈ Ω, 1/2 ≤ ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ z‖ ∧
        ‖finiteMarkedFactor L (complexity g p:ℝ) ⌊κ*(complexity g p:ℝ)⌋₊ z‖ ≤ 2) ∧
      AnalyticOnNhd ℂ (sourceFiniteModel g p L S Bc Yc κ) U ∧
      (∀ x ∈ Ico (0:ℝ) xCritical,
        sourceFiniteModel g p L S Bc Yc κ x ≠ 0 ∧ sourceMarkedFunction P g p x ≠ 0 ∧
        ‖sourceModelRelativeError P g p L S Bc Yc κ x‖ ≤ Cr*Real.exp (-a0*(complexity g p:ℝ)))) :
    ∃ c D τ b C H : ℝ, 0 < c ∧ c ≤ cU ∧ 0 < D ∧ 0 < τ ∧ 0 < b ∧ 1 ≤ C ∧ 1 < H ∧
      ∀ g : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
      ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ)=(complexity g p:ℝ)*Psi x →
        let h : ℝ := complexity g p
        let σ := Real.sqrt (h*euler Psi x)
        let m := min h (k:ℝ)
        let F := sourceCentered (sourceMarkedFunction P g p) x σ k
        let M := sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k
        AnalyticOnNhd ℂ F (Metric.closedBall 0 (c*Real.sqrt m)) ∧
        AnalyticOnNhd ℂ M (Metric.closedBall 0 (c*Real.sqrt m)) ∧
        (∀ w : ℂ, ‖w‖ ≤ c*Real.sqrt m →
          (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧ x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical ∧
          ‖F w‖ ≤ C*Real.exp (D*‖w‖^2+D*‖w‖) ∧ ‖M w‖ ≤ 4*Real.exp (D*‖w‖^2+D*‖w‖)) ∧
        (∀ u : ℝ, |u| ≤ c*Real.sqrt m →
          F u = M u*(1+sourceModelRelativeError P g p L S Bc Yc κ (x*Real.exp (u/σ)))/
            (1+sourceModelRelativeError P g p L S Bc Yc κ x) ∧
          ‖F u-M u‖ ≤ C*Real.exp (-a0*h+D*u^2+D*|u|)) ∧
        (η*h ≤ (k:ℝ) →
          let T := τ*Real.sqrt h
          16*T < c*Real.sqrt m ∧
          ∀ w : ℂ, ‖w‖ ≤ T → ‖F w-M w‖ ≤ C*Real.exp (-b*h)) := by
  obtain ⟨c,D,hc,hcc,hD,hphase⟩ := given_source_normalized_phase_bounds p hp Ω U S Bc Yc cU hcU hsource hmap
  obtain ⟨τ,b,Cs,Hs,hτ,hb,hCs,hHs,hslit⟩ := linear_source_slit_window c D Cr a0 η hc hD hCr ha0 hη
  let C : ℝ := max 12 (max (16*Cr) Cs)
  let H : ℝ := max 2 (max Hr Hs)
  have hC12 : 12 ≤ C := le_max_left _ _
  have hC16 : 16*Cr ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCCs : Cs ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hH : 1 < H := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨c,D,τ,b,C,H,hc,hcc,hD,hτ,hb,by linarith,hH,?_⟩
  intro g hs hg k _hk x hx hroot
  dsimp only
  let h : ℝ := complexity g p
  let σ : ℝ := Real.sqrt (h*euler Psi x)
  let r : ℝ := c*Real.sqrt (min h (k:ℝ))
  let F := sourceCentered (sourceMarkedFunction P g p) x σ k
  let M := sourceCentered (sourceFiniteModel g p L S Bc Yc κ) x σ k
  have hh1 : 1 ≤ h := (by norm_num : (1:ℝ)≤2).trans ((le_max_left _ _).trans hg)
  have hh : 0 < h := zero_lt_one.trans_le hh1
  have hgr : Hr ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have hgs : Hs ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hg
  have hhalf := (hslit h hgs (η*h) le_rfl).2.1
  have hεhalf : Cr*Real.exp (-a0*h) ≤ 1/2 := by
    have he : 0 ≤ Cr*Real.exp (-a0*h) := by positivity
    nlinarith
  have hnat := hnative g hgr
  have hmap' (w : ℂ) (hw : ‖w‖ ≤ r) :
      (x:ℂ)*Complex.exp (w/(σ:ℂ)) ∈ U ∧ x*Real.exp (w.re/σ) ∈ Ioo (0:ℝ) xCritical := by
    apply hmap h hh1 x hx w
    rw [←hroot]
    exact hw.trans (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _))
  have hphase' (w : ℂ) (hw : ‖w‖ ≤ r) := by
    have ht := hphase h hh1 x hx w
    rw [←hroot] at ht
    exact ht hw
  have hMbound : ∀ w : ℂ, ‖w‖ ≤ r → ‖M w‖ ≤ 4*Real.exp (D*‖w‖^2+D*‖w‖) :=
    source_centered_model_growth P g p k hs Ω U L S Bc Yc κ x σ r D hh hD.le hsource hx hroot
      hnat.1 (fun w hw => (hmap' w hw).1) hphase'
  have htrue := source_centered_true_and_real_growth P g p k hp hs L S Bc Yc κ x σ r D
    (Cr*Real.exp (-a0*h)) hD.le (by positivity) hεhalf hx (fun w hw => (hmap' w hw).2) hnat.2.2 hMbound
  have hFa : AnalyticOnNhd ℂ F (Metric.closedBall 0 r) :=
    source_centered_marked_analytic_on_closed_tilt P g p k U hsource.2.2.1 x σ r (fun w hw => (hmap' w hw).1)
  have hMa : AnalyticOnNhd ℂ M (Metric.closedBall 0 r) :=
    source_centered_analytic_on_closed_tilt _ U hnat.2.1 x σ r k (fun w hw => (hmap' w hw).1)
  refine ⟨hFa,hMa,?_,?_,?_⟩
  · intro w hw
    exact ⟨(hmap' w hw).1,(hmap' w hw).2,(htrue.1 w hw).trans
      (mul_le_mul_of_nonneg_right hC12 (Real.exp_pos _).le),hMbound w hw⟩
  · intro u hu
    refine ⟨(htrue.2 u hu).1,?_⟩
    calc
      _ ≤ 16*(Cr*Real.exp (-a0*h))*Real.exp (D*u^2+D*|u|) := (htrue.2 u hu).2
      _ = (16*Cr)*Real.exp (-a0*h+D*u^2+D*|u|) := by simp only [Real.exp_add];ring
      _ ≤ C*Real.exp (-a0*h+D*u^2+D*|u|) := mul_le_mul_of_nonneg_right hC16 (Real.exp_pos _).le
  · intro hlarge
    have hwindow := hslit h hgs (k:ℝ) hlarge
    refine ⟨hwindow.2.2.1,?_⟩
    intro w hw
    have hcmp := hwindow.2.2.2 F M (hFa.mono Metric.ball_subset_closedBall)
      (hMa.mono Metric.ball_subset_closedBall) hMbound
      (fun z hz => source_centered_marked_domination P g p k hp hs x σ ⟨hx.1.le,hx.2⟩ z
        ⟨(hmap' z hz.le).2.1.le,(hmap' z hz.le).2.2⟩)
      (sourceModelRelativeError P g p L S Bc Yc κ x)
      ((hnat.2.2 x ⟨hx.1.le,hx.2⟩).2.2.trans (by nlinarith [Real.exp_pos (-a0*h)]))
      (fun u hu => by
        refine ⟨sourceModelRelativeError P g p L S Bc Yc κ (x*Real.exp (u/σ)),?_,?_⟩
        · have ht := hmap' (u:ℂ) (by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu.le)
          exact ((hnat.2.2 _ ⟨ht.2.1.le,ht.2.2⟩).2.2).trans (by nlinarith [Real.exp_pos (-a0*h)])
        · dsimp only [F,M]
          rw [(htrue.2 u hu.le).1]
          ring) w hw
    exact hcmp.trans (mul_le_mul_of_nonneg_right hCCs (Real.exp_pos _).le)

end WP.HigherOrder.V5

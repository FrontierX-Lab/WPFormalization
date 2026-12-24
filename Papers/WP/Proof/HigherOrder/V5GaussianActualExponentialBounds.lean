import Papers.WP.Proof.HigherOrder.V5GaussianNormTailFamily
import Papers.WP.Proof.HigherOrder.V5GaussianActualFiniteModel
import Papers.WP.Proof.HigherOrder.V5SourceCertificateRate

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.Analysis.V5
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_connector_unit_exponential (τ : ℝ) (hτ : 0 < τ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ h : ℝ, H ≤ h →
      Real.sqrt h*τ^2*Real.exp (-h*τ^2/4) ≤ Real.exp (-(τ^2/16)*h) := by
  let b : ℝ := τ^2/4
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨max 1 (4*Real.log 8/b),le_max_left _ _,?_⟩
  intro h hh
  have hh1 : 1 ≤ h := (le_max_left _ _).trans hh
  have hhlog : 4*Real.log 8/b ≤ h := (le_max_right _ _).trans hh
  have hlog : Real.log 8 ≤ (b/4)*h := by
    have hm := (div_le_iff₀ hb).mp hhlog
    nlinarith only [hm]
  have h8 : 8 ≤ Real.exp ((b/4)*h) := by
    calc _ = Real.exp (Real.log 8) := (Real.exp_log (by norm_num : (0:ℝ) < 8)).symm
         _ ≤ _ := Real.exp_le_exp.mpr hlog
  have hs := linear_sqrt_exponential_bound b h hb hh1
  calc _ = τ^2*(Real.sqrt h*Real.exp (-b*h)) := by dsimp [b]; ring
       _ ≤ τ^2*((2/b)*Real.exp (-(b/2)*h)) := mul_le_mul_of_nonneg_left hs (sq_nonneg τ)
       _ = 8*Real.exp (-(b/2)*h) := by dsimp [b]; field_simp; ring
       _ ≤ Real.exp ((b/4)*h)*Real.exp (-(b/2)*h) := mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
       _ = _ := by rw [←Real.exp_add]; congr 1; dsimp [b]; ring

lemma gaussian_actual_polynomial_tail_linear_window (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (ν : ℝ) (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (L : ℕ → ℂ → ℂ)
    (C B : ℝ) (hC : 0 < C) (hB : 0 ≤ B)
    (hT : ∀ s, AnalyticOnNhd ℂ (gaussianTransformedAmplitude L D s)
      (D.domain ×ˢ Metric.ball 0 (2*D.radius)))
    (hraw : ∀ s, rawGaussianAmplitudeNorm L D s ≤ ENNReal.ofReal (C*B^s*(s.factorial:ℝ)))
    (τ : ℝ) (hτ : 0 < τ) (hτr : τ < D.radius) :
    ∃ cp Ctail : ℝ, 0 < cp ∧ cp ≤ 1/16 ∧ 0 < Ctail ∧
      ∀ Y ∈ D.domain, ∀ h : ℝ, 16 ≤ h → ∀ K : ℕ, (K:ℝ) ≤ cp*h →
      B*((K:ℝ)+1)/h ≤ 1/2 →
      (Real.sqrt h/(2*Real.pi))*
        (∑ s ∈ Finset.range (K+1),h⁻¹^s*
          ∫ w : ℝ in {w : ℝ | τ ≤ |w|},Real.exp (-h*w^2/2)*
            ‖gaussianTaylor (fun z => gaussianTransformedAmplitude L D s (Y,z)) (2*(K-s+1)) w‖) ≤
        Ctail*Real.exp (-(τ^2/8)*h) := by
  let R : ℝ := D.radius+τ
  let Dtail : ℝ := 2*max 1 R⁻¹
  let b : ℝ := τ^2/4
  have hR : 0 < R := by dsimp [R]; linarith only [D.radius_pos,hτ]
  have hR2 : R < 2*D.radius := by dsimp [R]; linarith only [hτr]
  have hD : 1 ≤ Dtail := by dsimp [Dtail]; linarith only [le_max_left (1:ℝ) R⁻¹]
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨cp,hcp,habsorb⟩ := linear_order_exponential_absorption Dtail b hD hb
  refine ⟨min cp (1/16),4*C*Real.sqrt (8*Real.pi)*Dtail^2,
    lt_min hcp (by norm_num),min_le_right _ _,by positivity,?_⟩
  intro Y hY h hh16 K hK hwindow
  have hh : 0 < h := lt_of_lt_of_le (by norm_num : (0:ℝ) < 16) hh16
  have hsmall : 8*((K:ℝ)+1) ≤ h := by
    have hK16 : (K:ℝ) ≤ (1/16)*h := hK.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hh.le)
    linarith only [hK16,hh16]
  let f : ℕ → ℂ → ℂ := fun s w => gaussianTransformedAmplitude L D s (Y,w)
  have hdiff : ∀ s, DifferentiableOn ℂ (f s) (Metric.closedBall 0 R) := by
    intro s w hw
    exact (hT s (Y,w) ⟨hY,(Metric.closedBall_subset_ball hR2) hw⟩).curry_right.differentiableAt.differentiableWithinAt
  have hbound : ∀ s w, w ∈ Metric.sphere (0:ℂ) R → ‖f s w‖ ≤ C*B^s*(s.factorial:ℝ) := by
    intro s w hw
    exact gaussian_transformed_bound_of_raw p Ω U S Bc Yc ν D L C B hC.le hB hraw s Y hY w
      ((Metric.closedBall_subset_ball hR2) (Metric.sphere_subset_closedBall hw))
  have ht := gaussian_gevrey_one_polynomial_norm_tail_family f C B R τ h hC.le hB hR hτ hh hdiff hbound K hwindow hsmall
  have ha := habsorb h hh.le K (hK.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hh.le))
  apply ht.trans
  calc _ = (4*C*Real.sqrt (8*Real.pi))*(Dtail^(2*(K+1))*Real.exp (-b*h)) := by dsimp [Dtail,b]; ring
       _ ≤ (4*C*Real.sqrt (8*Real.pi))*(Dtail^2*Real.exp (-(b/2)*h)) :=
         mul_le_mul_of_nonneg_left ha (by positivity)
       _ = _ := by dsimp [b]; ring

end WP.HigherOrder.V5

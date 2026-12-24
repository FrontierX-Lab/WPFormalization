import Papers.WP.Proof.HigherOrder.V5InteriorCoefficientExtension
import Papers.WP.Proof.HigherOrder.V5EndpointCoefficientExtension

/-! One common holomorphic G1 family extends the original extracted
coefficients across the whole closed physical interval, with the prescribed
critical limUnder and origin values. The given marked G1 producer remains
separate, and overlap equality is proved before finite-cover gluing. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Analysis.V5
lemma canonical_coefficient_gevrey_one_extension_of_marked_family (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (Ωf : Set ℂ) (f : ℕ → ℂ → ℂ) (C0 B0 : ℝ)
    (hΩf : IsOpen Ωf) (hcoverf : ∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ωf)
    (hC0 : 0 < C0) (hB0 : 0 < B0) (hfa : ∀ j, AnalyticOnNhd ℂ (f j) Ωf)
    (hf0 : ∀ z, f 0 z = 1)
    (hfr : ∀ j Y, Y ∈ Icc (0:ℝ) y₀ → f j (Y:ℂ) = (HigherOrder.markedCoefficient P p j Y:ℂ))
    (hfb : ∀ j z, z ∈ Ωf → ‖f j z‖ ≤ C0*B0^j*(j.factorial:ℝ)) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∃ (Ω : Set ℂ) (F : ℕ → ℂ → ℂ),
      IsOpen Ω ∧ (∀ Y ∈ Icc (0:ℝ) y₀, (Y:ℂ) ∈ Ω) ∧
      (∀ j, AnalyticOnNhd ℂ (F j) Ω) ∧
      (∀ j Y, Y ∈ Icc (0:ℝ) y₀ → F j (Y:ℂ) = (HigherOrder.extractedCoefficient P p j Y:ℂ)) ∧
      ∀ j z, z ∈ Ω → ‖F j z‖ ≤ C*B^j*(j.factorial:ℝ) := by
  have hlocal : ∀ Y0 ∈ Icc (0 : ℝ) y₀, ∃ r C B : ℝ, 0 < r ∧ 0 < C ∧ 0 < B ∧
      ∃ F : ℕ → ℂ → ℂ,
        (∀ j, AnalyticOnNhd ℂ (F j) (Metric.ball (Y0 : ℂ) r)) ∧
        (∀ j Y, Y ∈ Icc (0 : ℝ) y₀ → (Y : ℂ) ∈ Metric.ball (Y0 : ℂ) r →
          F j (Y : ℂ) = (HigherOrder.extractedCoefficient P p j Y : ℂ)) ∧
        ∀ j z, z ∈ Metric.ball (Y0 : ℂ) r → ‖F j z‖ ≤ C * B^j * (j.factorial : ℝ) := by
    intro Y0 hY0
    by_cases hz : Y0 = 0
    · subst Y0
      obtain ⟨F,η,C,B,hη,hηy,hC,hB,hFa,hF0,hFr,hCont,hLim⟩ :=
        HigherOrder.V5.origin_coefficient_gevrey_one_extension P p hp Ωf f C0 B0
          hΩf hcoverf hC0 hB0 hfa hf0 hfr hfb
      refine ⟨η/2,C,B,half_pos hη,hC,hB,F,?_,?_,?_⟩
      · intro j
        simpa only [Complex.ofReal_zero] using (hFa j).1.mono
          (Metric.ball_subset_ball (half_le_self hη.le))
      · intro j Y hY hdist
        have hd : |Y| < η/2 := by
          simpa only [Complex.ofReal_zero,Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] using hdist
        have hYη : Y ≤ η := (le_abs_self Y).trans (hd.le.trans (half_le_self hη.le))
        exact hFr j Y ⟨hY.1,hYη⟩
      · intro j z hz
        have hd : ‖z‖ < η/2 := by simpa only [Complex.ofReal_zero,Metric.mem_ball,dist_zero_right] using hz
        exact (hFa j).2 z (hd.le.trans (half_le_self hη.le))
    by_cases hcrit : Y0 = y₀
    · subst Y0
      obtain ⟨d⟩ := exists_criticalGaussianCoordinateData
      obtain ⟨F,R,C,B,hR,hRy,hC,hB,hFa,hFb,hFr,hEnd,hF0⟩ := critical_raw_coefficient_gevrey_one_extension d P p hp Ωf f C0 B0
        hΩf hcoverf hC0 hB0 hfa hfr hfb
      let G : ℕ → ℂ → ℂ := fun j z => F j ((y₀ : ℂ)-z)
      have hdist (z : ℂ) (hz : z ∈ Metric.ball (y₀ : ℂ) (R/2)) : ‖(y₀ : ℂ)-z‖ ≤ R := by
        have hd : ‖(y₀ : ℂ)-z‖ < R/2 := by
          simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
        exact hd.le.trans (half_le_self hR.le)
      refine ⟨R/2,C,B,half_pos hR,hC,hB,G,?_,?_,?_⟩
      · intro j z hz
        exact (hFa j _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using hdist z hz)).comp
          (analyticAt_const.sub analyticAt_id)
      · intro j Y hY hball
        have hd : |Y-y₀| < R/2 := by
          simpa only [Metric.mem_ball,complex_dist_ofReal_eq_real,Real.dist_eq] using hball
        have hδR : y₀-Y < R := by
          rw [abs_of_nonpos (sub_nonpos.mpr hY.2)] at hd
          linarith
        by_cases hYe : Y = y₀
        · subst Y
          dsimp only [G]
          rw [sub_self,hEnd j,HigherOrder.extractedCoefficient,
            ite_eq_right y₀_pos.ne',ite_eq_left rfl]
        have hYzero : Y ≠ 0 := by intro hzero; rw [hzero] at hδR; linarith
        have hδ : y₀-Y ∈ Ioo (0 : ℝ) R := ⟨sub_pos.mpr (lt_of_le_of_ne hY.2 hYe),hδR⟩
        dsimp only [G]
        rw [←Complex.ofReal_sub,HigherOrder.extractedCoefficient,ite_eq_right hYzero,ite_eq_right hYe]
        simpa only [sub_sub_cancel] using hFr (y₀-Y) hδ j
      · intro j z hz
        exact hFb j _ (hdist z hz)
    exact interior_extractedCoefficient_local_gevrey_one_extension P p hp Ωf f C0 B0
      hΩf hcoverf hC0 hB0 hfa hfr hfb Y0
      ⟨lt_of_le_of_ne hY0.1 (Ne.symm hz),lt_of_le_of_ne hY0.2 hcrit⟩
  obtain ⟨Ω,F,C,B,hΩ,hcover,hC,hB,hFa,hFr,hFb⟩ :=
    exists_common_bounded_complex_family_gevrey_one_extension 0 y₀
      (fun j Y => (HigherOrder.extractedCoefficient P p j Y : ℂ)) hlocal
  exact ⟨C,B,hC,hB,Ω,F,hΩ,hcover,hFa,hFr,hFb⟩

end WP.Analysis.V5

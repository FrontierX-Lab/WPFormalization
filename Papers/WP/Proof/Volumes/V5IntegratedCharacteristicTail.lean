import Papers.WP.Proof.Volumes.MarkedScaledFourierTail

/-! The full QL5 statement is an immediate weakening of the already proved
actual standardized Fourier-tail estimate. All cusp weights are retained. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientLaw
open WP Set MeasureTheory

theorem integrated_characteristic_tail_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ c₀ c₁ C M₀ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < C ∧ 0 < M₀ ∧
    ∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
      let h : ℝ := complexity g p
      let μ := h*Psi x
      let σ := Real.sqrt (h*euler Psi x)
      let M := min h μ
      M₀ ≤ M → ∀ T : ℝ, 1 ≤ T → T ≤ c₁*Real.sqrt M →
      (∫ t in {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ},
        ‖markedPGF P g p x (Complex.exp ((t/σ:ℝ)*Complex.I))‖) ≤
          C*Real.exp (-c₀*T^2)+C*Real.exp (-c₀*h) := by
  obtain ⟨c,C,hc,hC,hbound⟩ := scaledMarkedFourier_uniform_tail P
  refine ⟨c,1,C,32,hc,by norm_num,hC,by norm_num,?_⟩
  intro g hs x hx h μ σ M hM T hT hwindow
  have hMh : M ≤ h := min_le_left _ _
  have h32 : 32 ≤ complexity g p := by
    have h32R : (32:ℝ) ≤ (complexity g p:ℝ) := hM.trans hMh
    exact_mod_cast h32R
  have hM0 : 0 ≤ M := by linarith
  have hTsq : T^2 ≤ h := by
    have hTroot : T ≤ Real.sqrt M := by simpa only [one_mul] using hwindow
    have ht : T^2 ≤ (Real.sqrt M)^2 := pow_le_pow_left₀ (by linarith : 0 ≤ T) hTroot 2
    rw [Real.sq_sqrt hM0] at ht
    exact ht.trans hMh
  let A : Set ℝ := {t : ℝ | T < |t| ∧ |t| ≤ Real.pi*σ}
  let B : Set ℝ := {t : ℝ | T ≤ |t|}
  have hA : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isClosed_le continuous_abs continuous_const).measurableSet
  have hAB : A ⊆ B := fun _ ht => ht.1.le
  have heq : (∫ t in A, ‖markedPGF P g p x (Complex.exp ((t/σ:ℝ)*Complex.I))‖) =
      ∫ t in A, ‖scaledMarkedFourier P g p x t‖ := by
    apply setIntegral_congr_fun hA
    intro t ht
    have hperiod : t ∈ Icc (-(Real.pi*σ)) (Real.pi*σ) := abs_le.mp ht.2
    change _ = ‖Analysis.scaledCenteredFourier (markedPGF P g p x)
      ((complexity g p:ℝ)*Psi x) σ t‖
    rw [Analysis.scaledCenteredFourier_norm,Set.indicator_of_mem hperiod]
  rw [heq]
  have hmono : (∫ t in A, ‖scaledMarkedFourier P g p x t‖) ≤
      ∫ t in B, ‖scaledMarkedFourier P g p x t‖ :=
    setIntegral_mono_set (scaledMarkedFourier_integrable P g p x hx).norm.integrableOn
      (ae_of_all _ fun t => norm_nonneg _) (ae_of_all _ fun _ ht => hAB ht)
  have hb := hbound g p hp hs h32 x hx T (by linarith) hTsq
  exact (hmono.trans hb).trans (le_add_of_nonneg_right (by positivity))

end WP.V5.Stage1.CoefficientLaw

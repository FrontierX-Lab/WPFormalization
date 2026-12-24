import Papers.WP.Proof.HigherOrder.V5PoissonTailNormalization

noncomputable section
open Set MeasureTheory
namespace WP.HigherOrder.V5

/-- Remainder after retaining the Taylor terms of degrees 0 through 2K+1. -/
def actualPoissonTaylorTail (f : ℂ × ℂ → ℂ) (h k K : ℕ) : ℂ :=
  let ν : ℂ := (k:ℂ)/(h:ℂ)
  poissonCoefficientOperator h k (fun u => f (u,ν))-
    poissonCoefficientOperator h k
      (poissonTaylorPolynomial (fun u => f (u,ν)) ν (2*K+2))

/-- The explicit Fourier moment in the source remainder chain. -/
def poissonTailFourierMoment (k K : ℕ) (c : ℝ) : ℝ :=
  ∫ θ : ℝ in (-Real.pi)..Real.pi,
    |θ|^(2*K+2)*Real.exp (-c*(k:ℝ)*θ^2)

theorem poisson_central_tail_complete_proved (R : ℝ) (hR : 0 < R) :
    ∃ ν₀ r₀ c C C₁ C₂ : ℝ,
      0 < ν₀ ∧ 0 < r₀ ∧ r₀ < R/2 ∧ 2*ν₀ < r₀/2 ∧
      0 < c ∧ 0 < C ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ f : ℂ × ℂ → ℂ,
        AnalyticOnNhd ℂ f (Metric.ball 0 R ×ˢ Metric.ball 0 R) →
        (∀ z ∈ Metric.ball 0 R ×ˢ Metric.ball 0 R, ‖f z‖ ≤ 1) →
        ∀ h k K : ℕ, 1 ≤ h → 2*K ≤ h → (k:ℝ)/(h:ℝ) ≤ ν₀ →
          (1 ≤ k →
            let ν : ℝ := (k:ℝ)/(h:ℝ)
            ‖actualPoissonTaylorTail f h k K‖ ≤
              C/r₀^(2*K+2)/(poissonCenter k)*ν^(2*K+2)*poissonTailFourierMoment k K c ∧
            C/r₀^(2*K+2)/(poissonCenter k)*ν^(2*K+2)*poissonTailFourierMoment k K c ≤
              C₁^(K+1)*((K+1).factorial:ℝ)*ν^(K+1)/(h:ℝ)^(K+1) ∧
            C₁^(K+1)*((K+1).factorial:ℝ)*ν^(K+1)/(h:ℝ)^(K+1) ≤
              C₂^(K+1)*((K+1).factorial:ℝ)/(h:ℝ)^(K+1)) ∧
          (k = 0 → actualPoissonTaylorTail f h k K = 0) := by
  let ν₀ : ℝ := min (R/64) (1/2)
  let r₀ : ℝ := R/4
  let A : ℝ := Real.exp 1*Real.sqrt (Real.pi^3)/Real.pi
  let B : ℝ := Real.pi^2/r₀^2
  have hν₀ : 0 < ν₀ := lt_min (by positivity) (by norm_num)
  have hr₀ : 0 < r₀ := by dsimp [r₀];positivity
  have hνR : ν₀ ≤ R/64 := min_le_left _ _
  have hν1 : ν₀ ≤ 1/2 := min_le_right _ _
  have hA : 0 < A := by dsimp [A];positivity
  have hB : 0 < B := by dsimp [B];positivity
  obtain ⟨C₁,hC₁,habsorb⟩ := poisson_geometric_prefix_absorption A B 0 hA.le hB.le le_rfl
  have hC₁pos : 0 < C₁ := by linarith
  refine ⟨ν₀,r₀,2/Real.pi^2,1/Real.pi,C₁,C₁,hν₀,hr₀,by dsimp [r₀];linarith,
    by dsimp [r₀];linarith,by positivity,by positivity,hC₁pos,hC₁pos,?_⟩
  intro f hf hb h k K hh _hK hkν
  have hhR : (0:ℝ) < h := by exact_mod_cast hh
  have hν0 : (0:ℝ) ≤ (k:ℝ)/(h:ℝ) := by positivity
  have hνbound : (k:ℝ)/(h:ℝ) ≤ (2*r₀)/8 := by dsimp [r₀];linarith
  have hνR' : (k:ℝ)/(h:ℝ) < R := by linarith
  have hνnorm : ‖(k:ℂ)/(h:ℂ)‖ = (k:ℝ)/(h:ℝ) := by
    rw [norm_div,Complex.norm_natCast,Complex.norm_natCast]
  have hslicemem (u : ℂ) (hu : u ∈ Metric.closedBall (0:ℂ) (2*r₀)) :
      (u,(k:ℂ)/(h:ℂ)) ∈ Metric.ball 0 R ×ˢ Metric.ball 0 R := by
    have hu' : ‖u‖ ≤ 2*r₀ := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
    constructor
    · rw [Metric.mem_ball,dist_zero_right]
      dsimp [r₀] at hu'
      linarith
    · simpa only [Metric.mem_ball,dist_zero_right,hνnorm] using hνR'
  have hfs : AnalyticOnNhd ℂ (fun u => f (u,(k:ℂ)/(h:ℂ))) (Metric.closedBall 0 (2*r₀)) := by
    intro u hu
    exact (hf _ (hslicemem u hu)).comp (f := fun u : ℂ => (u,(k:ℂ)/(h:ℂ)))
      (analyticAt_id.prod analyticAt_const)
  have hbs : ∀ u ∈ Metric.closedBall (0:ℂ) (2*r₀), ‖f (u,(k:ℂ)/(h:ℂ))‖ ≤ 1 :=
    fun u hu => hb _ (hslicemem u hu)
  constructor
  · intro hk
    let ν : ℝ := (k:ℝ)/(h:ℝ)
    have hraw := poisson_taylor_raw_error (h:ℝ) (2*r₀) 1 hhR (by positivity)
      (by norm_num) k (K+1) hk hνbound (fun u => f (u,(k:ℂ)/(h:ℂ))) hfs hbs
    have hmajor := poisson_raw_majorant_factorial (h:ℝ) r₀ hhR hr₀ k (K+1) hk
    have hN : 2*(K+1) = 2*K+2 := by omega
    refine ⟨?_,?_,?_⟩
    · simp only [mul_one] at hraw
      rw [←poisson_raw_majorant_identity r₀ ((k:ℝ)/(h:ℝ))] at hraw
      simpa only [actualPoissonTaylorTail,poissonTailFourierMoment,hN,Complex.ofReal_natCast] using hraw
    · have hab : A*B^(K+1) ≤ C₁^(K+1) := by
        have ha := habsorb (K+1) (by omega)
        simpa only [zero_pow (by omega : K+1 ≠ 0),add_zero] using ha
      simp only [hN] at hmajor
      change (1/Real.pi)/r₀^(2*K+2)/(poissonCenter k)*ν^(2*K+2)*
        poissonTailFourierMoment k K (2/Real.pi^2) ≤ _
      apply hmajor.trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg (K+1).factorial)) (by positivity)) (by positivity)
    · have hνle : ν ≤ 1 := by dsimp [ν];linarith
      have hp : ν^(K+1) ≤ 1 := by exact pow_le_one₀ hν0 hνle
      calc
        _ ≤ C₁^(K+1)*((K+1).factorial:ℝ)*1/(h:ℝ)^(K+1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
        _ = _ := by ring
  · intro hk
    subst k
    unfold actualPoissonTaylorTail
    simp only [Nat.cast_zero,zero_div,poissonCoefficientOperator_zero]
    rw [poissonTaylorPolynomial_at_center _ 0 (2*K+2) (by omega),sub_self]

end WP.HigherOrder.V5

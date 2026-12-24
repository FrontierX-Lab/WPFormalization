import Papers.WP.Proof.HigherOrder.V5ActualCentralPoleNormalization
import Papers.WP.Proof.HigherOrder.V5LocalIntegralEveryLargeCutoff
import Papers.WP.Proof.HigherOrder.V5AllQuotientGlobalBounds
import Papers.WP.Proof.HigherOrder.V5UncorrectedFirstPoleConsequences
set_option maxHeartbeats 2200000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory Asymptotics
open WP.V5.Task2.HigherOrder.Repr2
open scoped Topology BigOperators

theorem poisson_poles_with_joint_local_cutoff_proved (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∃ Kc : ℕ, ∃ C₀ C H : ℝ,
      0 < C₀ ∧ 0 < C ∧ 1 < H ∧
      (∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ) = (complexity g p:ℝ)*Psi x →
          C₀*Real.log (complexity g p:ℝ) ≤ min (complexity g p:ℝ) (k:ℝ) →
          let h : ℝ := complexity g p
          let T := Real.sqrt (A₀*Real.log h)
          T^2 = A₀*Real.log h ∧
          ∃ F : ℂ → ℂ, IsLocalFiniteMarkedModel P g p k Kc x (16*T) F ∧
            ‖((Real.sqrt (h*euler Psi x)*cuspMass P g p k x:ℝ):ℂ)-
              (2*Real.pi:ℂ)⁻¹*(∫ t : ℝ in Icc (-T) T, F (Complex.I*(t:ℂ)))‖ ≤ C/h^2) ∧
      (∀ g k : ℕ, Stable g p → H ≤ (complexity g p:ℝ) →
        Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
        ∀ x ∈ Ioo (0:ℝ) xCritical, (k:ℝ) = (complexity g p:ℝ)*Psi x →
          let h : ℝ := complexity g p
          let M := min h (k:ℝ)
          let T := Real.sqrt (A₀*Real.log h)
          T^2 = A₀*Real.log h ∧
          ∃ J : ℂ → ℂ, IsLocalFiniteMarkedModel P g p k 0 x (16*T) J ∧
            ‖(∫ t : ℝ in (-T)..T, J ((t:ℂ)*Complex.I))/(2*Real.pi:ℂ)-
              (((1/Real.sqrt (2*Real.pi))*
                (1+∑ j ∈ Finset.Icc 1 3,
                  WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x/h^j):ℝ):ℂ)‖ ≤
                C*(1/M^4+1/h^2)) ∧
      (∀ j : ℕ, 1 ≤ j →
        (fun x : ℝ => WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x-
          PowerSeries.coeff j poissonStirlingSeries*Real.rpow (Psi x) (-(j:ℝ)))
          =O[𝓝[>] (0:ℝ)] (fun x => Real.rpow (Psi x) (1-(j:ℝ)))) ∧
      (∀ j : ℕ, 1 ≤ j → ∃ Cj η : ℝ, 0 < Cj ∧ 0 < η ∧ η < xCritical ∧
        ∀ x ∈ Ioo (xCritical-η) xCritical,
          |WP.V5.Task2.HigherOrder.gaussianModelCoefficient p j x| ≤ Cj ∧
          |uncorrectedPoissonQuotient p j x| ≤ Cj) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∃ Cj : ℝ, 0 < Cj ∧
        (∀ x ∈ Ioo (0:ℝ) xCritical,
          |uncorrectedPoissonQuotient p j x| ≤ Cj*(1+Real.rpow (Psi x) (1-(j:ℝ)))) ∧
        (∀ g : ℕ, Stable g p → ∀ x ∈ Ioo (0:ℝ) xCritical,
          1 ≤ (complexity g p:ℝ)*Psi x →
            |uncorrectedPoissonQuotient p j x/(complexity g p:ℝ)^j| ≤
              Cj/(complexity g p:ℝ))) ∧
      (∀ g k : ℕ, Stable g p →
        Real.rpow (complexity g p:ℝ) (1/4:ℝ) ≤ (k:ℝ) →
          1/(min (complexity g p:ℝ) (k:ℝ))^4 ≤ 1/(complexity g p:ℝ)) := by
  obtain ⟨Amin,hAmin,hlocal⟩ := local_integral_every_large_cutoff P p hp
  let A:ℝ := max Amin 12
  have hAminA:Amin ≤ A := le_max_left _ _
  have hA8:8 ≤ A := (show (8:ℝ)≤12 by norm_num).trans (le_max_right _ _)
  have hA:1 ≤ A := hAmin.trans hAminA
  obtain ⟨K,C0,Cl,Hl,hC0,hCl,hHl,hL⟩ := hlocal A hAminA
  obtain ⟨Cc,Hc,hCc,hHc,hC⟩ := actual_central_integral_source_poles P p hp A hA8
  let C:ℝ := max Cl Cc
  let H:ℝ := max Hl Hc
  have hCpos:0 < C := hCl.trans_le (le_max_left _ _)
  have hH:1 < H := hHl.trans_le (le_max_left _ _)
  refine ⟨A,hA,K,C0,C,H,hC0,hCpos,hH,?_,?_,
    all_uncorrected_principal_poles P p hp,all_critical_uncorrected_bounds p hp,
    (fun j hj _=>all_quotient_global_residual_and_scaled P p hp j hj),?_⟩
  · intro g k hs hg x hx hk hw
    obtain ⟨hT2,F,hF,he⟩ := hL g k hs ((le_max_left _ _).trans hg) x hx hk hw
    refine ⟨hT2,F,hF,he.trans ?_⟩
    exact div_le_div_of_nonneg_right (le_max_left Cl Cc) (sq_nonneg _)
  · intro g k hs hg hk x hx hmean
    obtain ⟨hT2,J,hJ,he⟩ := hC g k hs ((le_max_right _ _).trans hg) hk x hx hmean
    refine ⟨hT2,J,hJ,he.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_right Cl Cc) (by positivity)
  · intro g k hs hk
    exact stable_fourth_root_minimum_inverse_scale g p k hs hk
end WP.HigherOrder.V5

import Papers.WP.Proof.HigherOrder.V5NumeratorPrincipalPole
noncomputable section
namespace WP.HigherOrder.V5
open WP.V5.Task2.HigherOrder Set Filter Asymptotics
open scoped Topology

lemma all_uncorrected_principal_poles_weight (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) (j:ℕ) (hj:1 ≤ j) :
    (fun x:ℝ=>gaussianModelCoefficient p j x-PowerSeries.coeff j poissonStirlingSeries/(Psi x)^j)
      =O[𝓝[>] (0:ℝ)] originInverseWeight (2*j-2) := by
  have hb := (numerator_principal_origin_bound P p hp j hj).sub (numerator_mixed_origin_bound P p hp j hj)
  apply hb.congr_left
  intro x
  ring

lemma source_principal_pole_rate (j:ℕ) (hj:1 ≤ j) :
    originInverseWeight (2*j-2)=ᶠ[𝓝[>] (0:ℝ)]
      (fun x:ℝ=>Real.rpow (Psi x) (1-(j:ℝ))) := by
  have he:2*j-2=2*(j-1) := by omega
  have heR:1-(j:ℝ)=-((j-1:ℕ):ℝ) := by rw [Nat.cast_sub hj];norm_num
  rw [he]
  filter_upwards [origin_inverse_weight_even (j-1)] with x hx
  rw [hx,heR,negative_nat_rpow_eq_div,one_div]

lemma all_uncorrected_principal_poles (P:PsiTheory) (p:ℕ) (hp:1 ≤ p) :
    ∀ j:ℕ, 1 ≤ j →
      (fun x:ℝ=>gaussianModelCoefficient p j x-
        PowerSeries.coeff j poissonStirlingSeries*Real.rpow (Psi x) (-(j:ℝ)))
        =O[𝓝[>] (0:ℝ)] (fun x=>Real.rpow (Psi x) (1-(j:ℝ))) := by
  intro j hj
  have hb := all_uncorrected_principal_poles_weight P p hp j hj
  apply hb.congr' _ (source_principal_pole_rate j hj)
  exact Filter.Eventually.of_forall (fun x=>by dsimp only;rw [negative_nat_rpow_eq_div];ring)
end WP.HigherOrder.V5

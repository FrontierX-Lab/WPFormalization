import Papers.WP.Proof.Spectral.Huang.RawUpper.VolumeEnvelopeUpper
import Mathlib.Data.Nat.Factorial.BigOperators

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Finset

/-- Actual stable volumes with the harmless sqrt denominator removed. -/
theorem stable_volume_factorial_upper (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ U : ℝ,1 ≤ U ∧ ∀g n:ℕ,Stable g n →
      cuspVolume G g n ≤ U*(4*Real.pi^2)^(2*g+n-3)*((2*g+n-3).factorial:ℝ) := by
  obtain ⟨U,hU,h⟩ := RawUpper.cuspVolume_stable_upper P G
  refine ⟨U,hU,?_⟩
  intro g n hs
  have hc : 1 ≤ complexity g n := by unfold Stable complexity at *;omega
  have hsq : (1:ℝ) ≤ Real.sqrt (complexity g n:ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hc : (1:ℝ)≤complexity g n)
  exact (h g n hs).trans ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hsq)).mpr
    (le_mul_of_one_le_right (by positivity) hsq))

/-- A finite actual product keeps the TOTAL factorial/exponential budget.
No independent factor is bounded by the whole order, so no artificial quadratic
order loss is introduced. This follows from the proved actual volume envelope. -/
theorem stable_volume_product_upper (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ U : ℝ,1 ≤ U ∧ ∀(ι:Type)[Fintype ι](g n:ι→ℕ),(∀i,Stable (g i) (n i)) →
      (∏i,cuspVolume G (g i) (n i)) ≤ U^(Fintype.card ι)*
        (4*Real.pi^2)^(∑i,(2*g i+n i-3))*((∑i,(2*g i+n i-3)).factorial:ℝ) := by
  obtain ⟨U,hU,h⟩ := stable_volume_factorial_upper P G
  refine ⟨U,hU,?_⟩
  intro ι _ g n hs
  have hprod : (∏i,cuspVolume G (g i) (n i)) ≤
      ∏i,U*(4*Real.pi^2)^(2*g i+n i-3)*((2*g i+n i-3).factorial:ℝ) := by
    apply prod_le_prod₀
    · intro i hi
      unfold cuspVolume wpVolume
      positivity
    · intro i hi
      exact h (g i) (n i) (hs i)
  have hf : (∏i,((2*g i+n i-3).factorial:ℝ)) ≤ ((∑i,(2*g i+n i-3)).factorial:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.prod_factorial_dvd_factorial_sum univ (fun i=>2*g i+n i-3))
  calc
    _ ≤ _ := hprod
    _ = U^(Fintype.card ι)*(4*Real.pi^2)^(∑i,(2*g i+n i-3))*
        (∏i,((2*g i+n i-3).factorial:ℝ)) := by
      rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)

/-- Boundary product version, on physical lengths and the same G family. -/
theorem stable_boundary_product_upper (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ U : ℝ,1 ≤ U ∧ ∀(ι:Type)[Fintype ι](g n:ι→ℕ),(∀i,Stable (g i) (n i)) →
      ∀L:(i:ι)→Fin (n i)→ℝ,(∀i j,0 ≤ L i j) →
      (∏i,wpVolume G (g i) (n i) (L i)) ≤ U^(Fintype.card ι)*
        (4*Real.pi^2)^(∑i,(2*g i+n i-3))*((∑i,(2*g i+n i-3)).factorial:ℝ)*
          Real.exp ((∑i,∑j,L i j)/2) := by
  obtain ⟨U,hU,h⟩ := stable_volume_product_upper P G
  refine ⟨U,hU,?_⟩
  intro ι _ g n hs L hL
  calc
    _ ≤ ∏i,cuspVolume G (g i) (n i)*Real.exp ((∑j,L i j)/2) := by
      apply prod_le_prod₀
      · intro i hi
        unfold wpVolume
        positivity
      · intro i hi
        exact RawUpper.wpVolume_stable_boundary_upper P G (g i) (n i) (hs i) (L i) (hL i)
    _ = (∏i,cuspVolume G (g i) (n i))*Real.exp ((∑i,∑j,L i j)/2) := by
      rw [prod_mul_distrib,←Real.exp_sum,←sum_div]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h ι g n hs) (Real.exp_pos _).le

end WP.V5.Spectral.RetainedProof

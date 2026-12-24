import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.MVWeighted
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.WellKnown

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open scoped BigOperators

def mvExp : MV := (PowerSeries.exp ℝ).toMvPowerSeries none

theorem mvExp_coeff_single (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single none n) mvExp = (n.factorial : ℝ)⁻¹ := by
  have hh := MvPowerSeries.coeff_embDomain_rename (Function.Embedding.punit (none : Option (Fin 4)))
    (PowerSeries.exp ℝ) (Finsupp.single () n)
  rw [Finsupp.embDomain_single] at hh
  simpa [mvExp, PowerSeries.toMvPowerSeries_apply, Function.Embedding.punit,
    PowerSeries.exp, PowerSeries.coeff_mk] using hh

theorem mvExp_coeff_zero_off_axis (α : MVIndex) (hα : α ∉ Set.range (Finsupp.single none : ℕ → MVIndex)) :
    MvPowerSeries.coeff α mvExp = 0 := by
  apply MvPowerSeries.coeff_rename_eq_zero (fun _ : Unit => (none : Option (Fin 4))) (PowerSeries.exp ℝ)
  rintro ⟨β,rfl⟩
  apply hα
  refine ⟨β (),?_⟩
  ext s
  simp [Finsupp.mapDomain, Finsupp.single_apply, Finsupp.sum_fintype]

theorem mvExp_coeff (α : MVIndex) : MvPowerSeries.coeff α mvExp =
    if α=Finsupp.single none (α none) then ((α none).factorial : ℝ)⁻¹ else 0 := by
  by_cases h : α=Finsupp.single none (α none)
  · rw [ite_eq_left h, h, mvExp_coeff_single]
    simp
  · rw [ite_eq_right h]
    apply mvExp_coeff_zero_off_axis
    rintro ⟨n,rfl⟩
    simp at h

theorem mvPositive_exp : mvPositive mvExp := by
  intro α
  rw [mvExp_coeff]
  split_ifs <;> positivity

theorem mvSummable_exp (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : mvSummable mvExp r := by
  have hi : Function.Injective (Finsupp.single none : ℕ → MVIndex) := by
    intro i j hij
    simpa using congrArg (fun α : MVIndex => α none) hij
  apply (hi.summable_iff ?_).1
  · change Summable (fun n : ℕ => mvWeight mvExp r (Finsupp.single none n))
    apply Summable.of_nonneg_of_le (fun n => mvWeight_nonneg mvPositive_exp hr _) _
      (summable_geometric_of_lt_one hr hr1)
    intro n
    simp only [mvWeight, mvExp_coeff_single, WP.multiDegree, Finsupp.sum_single_index]
    apply mul_le_of_le_one_left (pow_nonneg hr _)
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  · intro α hα
    simp only [mvWeight, mvExp_coeff_zero_off_axis α hα, zero_mul]

theorem mvExp_constant : MvPowerSeries.constantCoeff mvExp = 1 := by
  simpa using mvExp_coeff_single 0

theorem mvPositive_exp_sub_one : mvPositive (mvExp-1) := by
  intro α
  by_cases hα : α=0
  · subst α
    simp only [map_sub, MvPowerSeries.coeff_zero_eq_constantCoeff, mvExp_constant, map_one, sub_self, le_refl]
  · simpa only [map_sub, MvPowerSeries.coeff_one, ite_eq_right hα, sub_zero] using mvPositive_exp α

theorem mvSummable_exp_sub_one (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : mvSummable (mvExp-1) r := by
  exact ((mvSummable_exp r hr hr1).sub (mvSummable_one r)).congr (fun α => by simp [mvWeight, sub_mul])

end WP.V5.PolynomialCertificate.Completion

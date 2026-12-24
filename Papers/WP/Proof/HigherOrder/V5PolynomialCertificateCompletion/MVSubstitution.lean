import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.MVWeighted
import Mathlib.RingTheory.MvPowerSeries.Equiv

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open scoped BigOperators
open WP.Majorant

def mvSubstitution (U : Fin 4 → PowerSeries ℝ) (hU : ∀ i, PowerSeries.coeff 0 (U i)=0) :
    MV →ₐ[ℝ] PowerSeries ℝ :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero (a := argumentSeries U)
    (by intro s; change PowerSeries.constantCoeff (argumentSeries U s)=0; rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact argumentSeries_zero U hU s))

theorem substitutionCoeff_eq_finsum (f : MV) (U : Fin 4 → PowerSeries ℝ)
    (hU : ∀ i, PowerSeries.coeff 0 (U i)=0) (n : ℕ) :
    WP.substitutionCoeff f U n = ∑ᶠ α : MVIndex,
      MvPowerSeries.coeff α f*PowerSeries.coeff n
        (PowerSeries.X^(α none)*∏ i, U i^(α (some i))) := by
  classical
  let enc : (Option (Fin 4) → Fin (n+1)) → MVIndex :=
    fun β => Finsupp.equivFunOnFinite.symm (fun s => (β s).val)
  have henc : Function.Injective enc := by
    intro β γ h
    funext s
    apply Fin.ext
    exact congrArg (fun α : MVIndex => α s) h
  let term : MVIndex → ℝ := fun α => MvPowerSeries.coeff α f*PowerSeries.coeff n
    (PowerSeries.X^(α none)*∏ i, U i^(α (some i)))
  have hs : Function.support term ⊆ (Finset.univ.image enc : Finset MVIndex) := by
    intro α hα
    have hd : WP.multiDegree α ≤ n := by
      by_contra h
      have hz := monomial_argument_coeff_zero α U hU n (by omega)
      exact hα (by simp only [term, hz, mul_zero])
    have hb (s : Option (Fin 4)) : α s < n+1 := by
      have hh : α s ≤ WP.multiDegree α := by
        rw [multiDegree_eq_sum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      omega
    exact Finset.mem_image.mpr ⟨fun s => ⟨α s,hb s⟩,Finset.mem_univ _,by ext s; rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image (by exact fun _ _ _ _ h => henc h)]
  unfold WP.substitutionCoeff
  apply Finset.sum_congr rfl
  intro β _
  by_cases hd : (∑ s, (β s).val) ≤ n
  · simp only [ite_eq_left hd, term, enc, Finsupp.coe_equivFunOnFinite_symm]
  · rw [ite_eq_right hd]
    have hh : n < WP.multiDegree (enc β) := by
      simpa only [multiDegree_eq_sum, enc, Finsupp.coe_equivFunOnFinite_symm] using Nat.lt_of_not_ge hd
    simp only [term, monomial_argument_coeff_zero (enc β) U hU n hh, mul_zero]

theorem mvSubstitution_coeff (f : MV) (U : Fin 4 → PowerSeries ℝ)
    (hU : ∀ i, PowerSeries.coeff 0 (U i)=0) (n : ℕ) :
    PowerSeries.coeff n (mvSubstitution U hU f) = WP.substitutionCoeff f U n := by
  rw [substitutionCoeff_eq_finsum f U hU n]
  unfold mvSubstitution
  rw [MvPowerSeries.substAlgHom_apply]
  change MvPowerSeries.coeff (Finsupp.single () n) (MvPowerSeries.subst (argumentSeries U) f) = _
  rw [MvPowerSeries.coeff_subst]
  · apply finsum_congr
    intro α
    congr 1
    rw [Finsupp.prod_fintype]
    · rw [Fintype.prod_option]
      rfl
    · intro s
      exact pow_zero _
  · exact MvPowerSeries.hasSubst_of_constantCoeff_zero (a := argumentSeries U)
      (by intro s; change PowerSeries.constantCoeff (argumentSeries U s)=0; rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact argumentSeries_zero U hU s)

@[simp] theorem mvSubstitution_C (U : Fin 4 → PowerSeries ℝ) (hU) (c : ℝ) :
    mvSubstitution U hU (MvPowerSeries.C c) = PowerSeries.C c := by
  exact (mvSubstitution U hU).commutes c

@[simp] theorem mvSubstitution_X (U : Fin 4 → PowerSeries ℝ) (hU) (s : Option (Fin 4)) :
    mvSubstitution U hU (MvPowerSeries.X s) = argumentSeries U s := by
  exact MvPowerSeries.substAlgHom_X _ s

theorem mvSubstitution_inverse (U : Fin 4 → PowerSeries ℝ) (hU) (f : MV)
    (hf : MvPowerSeries.constantCoeff f = 1) :
    mvSubstitution U hU (f⁻¹) = (mvSubstitution U hU f)⁻¹ := by
  have hprod := congrArg (mvSubstitution U hU) (MvPowerSeries.inv_mul_cancel f (by rw [hf]; norm_num))
  rw [map_mul, map_one] at hprod
  apply (PowerSeries.eq_inv_iff_mul_eq_one ?_).2 hprod
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, mvSubstitution_coeff,
    substitutionCoeff_zero, MvPowerSeries.coeff_zero_eq_constantCoeff, hf]
  norm_num

end WP.V5.PolynomialCertificate.Completion

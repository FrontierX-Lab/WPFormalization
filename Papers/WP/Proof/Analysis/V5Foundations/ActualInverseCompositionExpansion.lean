import Papers.WP.Proof.Analysis.V5Foundations.ActualCompositionCoefficients
import Papers.WP.Proof.Analysis.LogCoefficients
/-! Exact finite ordered-composition expansion of a normalized analytic
inverse, proved through its actual normalized local logarithm. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsLogRecurrenceProof
open Set Filter WP.Analysis WP.V5.Task2.Foundations
open scoped Topology

lemma normalized_inverse_expansion (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (ha : f 0≠0) (n : ℕ) :
    f 0*WP.coeff (fun z => (f z)⁻¹) n =
      ∑ k ∈ Finset.range (n+1),
        PowerSeries.coeff n ((taylor (fun z => Complex.log (f 0/f z)))^k)/(k.factorial:ℂ) := by
  let L : ℂ → ℂ := fun z => Complex.log (f 0/f z)
  have hL : AnalyticAt ℂ L 0 := (analyticAt_const.div hf ha).clog (by simp [ha])
  have hL0 : L 0=0 := by simp [L]
  have he : (fun z => Complex.exp (L z)) =ᶠ[𝓝 0] (fun z => f 0*(f z)⁻¹) := by
    filter_upwards [hf.continuousAt.eventually_ne ha] with z hz
    dsimp [L]
    rw [Complex.exp_log (div_ne_zero ha hz),div_eq_mul_inv]
  have hc := congrArg (PowerSeries.coeff n) (taylor_congr he)
  rw [taylor_const_mul,PowerSeries.coeff_C_mul] at hc
  simp only [taylor_coeff] at hc
  rw [←hc,taylor_exp_coeff_finite L hL hL0]

lemma normalized_inverse_composition_tail (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (ha : f 0≠0) (m : ℕ) :
    f 0*WP.coeff (fun z => (f z)⁻¹) (m+1) =
      WP.coeff (fun z => Complex.log (f 0/f z)) (m+1)+
      ∑ k ∈ Finset.Icc 2 (m+1),
        (∑ a ∈ positiveCompositions (m+1) k,
          ∏ i,WP.coeff (fun z => Complex.log (f 0/f z)) (a i).val)/(k.factorial:ℂ) := by
  classical
  let L : ℂ → ℂ := fun z => Complex.log (f 0/f z)
  have hP : PowerSeries.constantCoeff (taylor L)=0 := by simp [taylor_constant,L,ha]
  have hs : Finset.range (m+1+1) = insert 0 (insert 1 (Finset.Icc 2 (m+1))) := by
    ext k
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Icc]
    omega
  have he := normalized_inverse_expansion f hf ha (m+1)
  rw [hs,Finset.sum_insert (by simp),Finset.sum_insert (by simp)] at he
  simp only [pow_zero,PowerSeries.coeff_one,Nat.succ_ne_zero,ite_false,Nat.factorial_zero,
    Nat.cast_one,pow_one,Nat.factorial_one,div_one,zero_add,taylor_coeff] at he
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro k _hk
  congr 1
  have hp := power_coefficient_positive_compositions (taylor L) hP (m+1) k
  simpa only [taylor_coeff] using hp

end WP.V5.FoundationsLogRecurrenceProof

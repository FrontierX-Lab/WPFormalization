import Papers.WP.Proof.Spectral.Funnel.WaistFillingComplement.FiniteOrbital
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangOrbital
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.WaistComplement
open Finset WP.V5.Spectral.NativeSLPrimitiveProof

/-- Exact infinite positive-repetition series equals the original canonical
finite orbital term. Only the test's actual support is used. -/
theorem waist_tsum_eq_repeatedOrbitalTerm (f : ℝ→ℝ) (T ell : ℝ) (hell : 0<ell)
    (hcut : ∀x:ℝ,T < |x|→f x=0) :
    (∑'k:ℕ,ell*f (((k+1:ℕ):ℝ)*ell)/Real.sinh (((k+1:ℕ):ℝ)*ell/2))=
      repeatedOrbitalTerm f T ell := by
  classical
  let a : ℕ→ℝ := fun k=>ell*f (((k+1:ℕ):ℝ)*ell)/Real.sinh (((k+1:ℕ):ℝ)*ell/2)
  have hout : ∀k:ℕ,k∉range ⌊T/ell⌋₊→a k=0 := by
    intro k hk
    have hlarge : ⌊T/ell⌋₊<k+1 := by
      simp only [mem_range,not_lt] at hk
      omega
    have hf := WP.V5.Spectral.huang_repetition_vanish f T hcut hell hlarge
    dsimp [a]
    rw [hf,mul_zero,zero_div]
  change (∑'k:ℕ,a k)=_
  rw [tsum_eq_sum hout]
  unfold repeatedOrbitalTerm
  apply sum_bij (fun k _=>k+1)
  · intro k hk
    simp only [mem_range] at hk
    simp only [mem_Icc]
    omega
  · intro k hk l hl he
    omega
  · intro k hk
    simp only [mem_Icc] at hk
    refine ⟨k-1,?_,?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro k hk
    rfl

end WP.V5.Spectral.WaistComplement

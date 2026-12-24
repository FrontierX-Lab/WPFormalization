import Papers.WP.Proof.Spectral.OperatorFormCore.NonnegativeGraphShiftedInverse
import Papers.WP.Proof.Spectral.Classical.UnboundedResolventReduction

noncomputable section
set_option autoImplicit false

open Set
open scoped InnerProductSpace

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Nonnegativity of the original closed self-adjoint graph excludes every
negative real spectral value on the same partial operator domain. -/
theorem nonnegative_selfAdjoint_realSpectrum_subset (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hClosed : A.IsClosed)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : H) (A u)).re) :
    realSpectrum A ⊆ Ici 0 := by
  obtain ⟨R, hRight, hLeft, hR, hSpec⟩ :=
    nonnegative_selfAdjoint_graph_shiftedInverse A hA hClosed hPos
  have hRright (y : H) : ∃ hy : R y ∈ A.domain, A ⟨R y, hy⟩ - (-1 : ℂ) • R y = y := by
    simpa only [neg_one_smul, sub_neg_eq_add] using hRight y
  have hRleft (x : A.domain) : R (A x - (-1 : ℂ) • (x : H)) = (x : H) := by
    simpa only [neg_one_smul, sub_neg_eq_add] using hLeft x
  intro eigenvalue heigenvalue
  change ¬ IsResolventAt A (eigenvalue : ℂ) at heigenvalue
  have hPlus : eigenvalue + 1 ≠ 0 := by
    intro he
    have hx : eigenvalue = -1 := by linarith
    apply heigenvalue
    rw [hx, Complex.ofReal_neg, Complex.ofReal_one]
    exact ⟨R, hRright, hRleft⟩
  have hInv : ((eigenvalue + 1)⁻¹ : ℝ) ∈ spectrum ℝ R := by
    have hzC : (((eigenvalue + 1)⁻¹ : ℝ) : ℂ) ∈ spectrum ℂ R := by
      by_contra hz
      apply heigenvalue
      have hReigenvalue := bounded_resolvent_inverse_shift_of_notMem_spectrum A (-1) _
        (Complex.ofReal_ne_zero.mpr (inv_ne_zero hPlus)) R hRright hRleft hz
      rw [← Complex.ofReal_inv, inv_inv, Complex.ofReal_add, Complex.ofReal_one] at hReigenvalue
      convert hReigenvalue using 1 <;> ring
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hR.spectrumRestricts.apply_mem hzC
  have hb := hSpec hInv
  have hDenom : 0 < eigenvalue + 1 := by
    apply inv_pos.mp
    exact lt_of_le_of_ne hb.1 (inv_ne_zero hPlus).symm
  have hOne : 1 ≤ eigenvalue + 1 := (inv_le_inv₀ hDenom zero_lt_one).1
    (by simpa only [inv_one] using hb.2)
  change 0 ≤ eigenvalue
  linarith

end WP.V5.Spectral.OperatorFormCore

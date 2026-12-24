import Papers.WP.Proof.Spectral.OperatorFormCore.BottomEigenvalue

/-! A quadratic lower bound on a graph core passes to the literal real spectrum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set InnerProductSpace

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H]

omit [CompleteSpace H] [Nontrivial H] in
/-- A closed quadratic inequality on a graph core holds on the original graph. -/
theorem quadratic_lowerBound_of_graphCore (A : H →ₗ.[ℂ] H) (D : Submodule ℂ (H × H))
    (hD : D.topologicalClosure = A.graph) (b : ℝ)
    (hBound : ∀ p ∈ D, b * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re) (u : A.domain) :
    b * ‖(u : H)‖ ^ 2 ≤ (inner ℂ (u : H) (A u)).re := by
  let K : Set (H × H) := {p | b * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re}
  have hClosed : IsClosed K :=
    isClosed_le (continuous_const.mul (continuous_fst.norm.pow 2))
      (Complex.continuous_re.comp (continuous_fst.inner continuous_snd))
  have hMem : ((u : H), A u) ∈ D.topologicalClosure := by
    rw [hD]
    exact A.mem_graph_iff.mpr ⟨u, rfl, rfl⟩
  exact closure_minimal hBound hClosed hMem

/-- A quadratic lower bound for the actual self-adjoint graph is a lower
bound for its real spectrum. -/
theorem spectralBottom_least_of_quadraticLowerBound (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (hClosed : A.IsClosed) (b : ℝ) (hb : 0 ≤ b)
    (hBound : ∀ u : A.domain, b * ‖(u : H)‖ ^ 2 ≤ (inner ℂ (u : H) (A u)).re) :
    b ≤ sInf (realSpectrum A) := by
  have hP (u : A.domain) : 0 ≤ (inner ℂ (u : H) (A u)).re :=
    (mul_nonneg hb (sq_nonneg _)).trans (hBound u)
  obtain ⟨R, hRight, hLeft, hR, _⟩ :=
    nonnegative_selfAdjoint_graph_shiftedInverse A hA hClosed hP
  have hOne : 0 < b + 1 := by positivity
  have hRnorm : ‖R‖ ≤ (b + 1)⁻¹ := by
    apply R.opNorm_le_bound (inv_nonneg.mpr hOne.le)
    intro y
    obtain ⟨hy, he⟩ := hRight y
    by_cases hz : R y = 0
    · rw [hz, norm_zero]
      positivity
    have hyPos : 0 < ‖R y‖ := norm_pos_iff.mpr hz
    have hI : (b + 1) * ‖R y‖ ^ 2 ≤ (inner ℂ (R y) y).re := by
      calc
        _ ≤ (inner ℂ (R y) (A ⟨R y, hy⟩ + R y)).re := by
          have hSelf : (inner ℂ (R y) (R y)).re = ‖R y‖ ^ 2 :=
            inner_self_eq_norm_sq (𝕜 := ℂ) (R y)
          rw [inner_add_right, Complex.add_re, hSelf]
          have h := hBound ⟨R y, hy⟩
          change b * ‖R y‖ ^ 2 ≤ (inner ℂ (R y) (A ⟨R y, hy⟩)).re at h
          linarith only [h]
        _ = _ := by rw [he]
    have hC : (b + 1) * ‖R y‖ ^ 2 ≤ ‖R y‖ * ‖y‖ :=
      hI.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    have hM : (b + 1) * ‖R y‖ ≤ ‖y‖ := by
      apply le_of_mul_le_mul_left _ hyPos
      convert hC using 1
      ring
    calc
      ‖R y‖ ≤ ‖y‖ / (b + 1) := (le_div_iff₀ hOne).mpr (by rwa [mul_comm])
      _ = (b + 1)⁻¹ * ‖y‖ := by rw [div_eq_mul_inv, mul_comm]
  let t := sInf (realSpectrum A)
  have ht : t ∈ realSpectrum A := (nonnegative_realSpectrum_isLeast A hA hClosed hP).1
  have ht₀ : 0 ≤ t := nonnegative_selfAdjoint_realSpectrum_subset A hA hClosed hP ht
  have htOne : 0 < t + 1 := by positivity
  have hRec := (mem_realSpectrum_iff_reciprocal_mem A R hR hRight hLeft t htOne.ne').mp ht
  have hNorm : (t + 1)⁻¹ ≤ ‖R‖ := by
    simpa only [Real.norm_of_nonneg (inv_pos.mpr htOne).le] using spectrum.norm_le_norm_of_mem hRec
  have hCompare := (inv_le_inv₀ htOne hOne).mp (hNorm.trans hRnorm)
  linarith only [hCompare]

end WP.V5.Spectral.OperatorFormCore

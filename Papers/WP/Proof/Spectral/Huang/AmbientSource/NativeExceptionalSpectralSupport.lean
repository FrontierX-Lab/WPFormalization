import Papers.WP.Proof.Spectral.Huang.AmbientSource.FiniteSpectralSupport
import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativeContinuousMultiplier
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.FiniteSubquarter
import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtensionObjects

/-! The original Huang smooth test has finite spectral support on the true
shifted inverse. Its support uses the literal energy threshold. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators CStarAlgebra InnerProductSpace

namespace WP.V5.Spectral.HuangContinuous

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.CriticalMeanProof

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
  (hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))

/-- The finite relative spectrum contains the normalized constant and
every strictly positive eigenvalue below one quarter. -/
def actualExceptionalEnergySet : Finset ℝ :=
  insert 0 (ActualOperator.finite_actual_positive_subquarter_eigenvalues Γ hG).toFinset

theorem mem_actualExceptionalEnergySet (ell : ℝ) :
    ell ∈ actualExceptionalEnergySet Γ hG ↔
      ell = 0 ∨ (0 < ell ∧ ell < 1 / 4 ∧
        IsEigenvalue (ActualOperator.laplacian Γ hG) ell) := by
  simp only [actualExceptionalEnergySet, Finset.mem_insert, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]

private theorem native_shiftedInverse_energy_mem_realSpectrum {x : ℝ}
    (hx : x ∈ spectrum ℝ (nativeShiftedInverse Γ hG hNC)) (hx₀ : x ≠ 0) :
    x⁻¹ - 1 ∈ realSpectrum (ActualOperator.laplacian Γ hG) := by
  let A := ActualOperator.laplacian Γ hG
  let R := nativeShiftedInverse Γ hG hNC
  have hSelf : IsSelfAdjoint R := nativeShiftedInverse_selfAdjoint Γ hG hNC
  have hxC : (x : ℂ) ∈ spectrum ℂ R := by
    have hImage : Complex.reCLM '' spectrum ℂ R = spectrum ℝ R :=
      hSelf.spectrumRestricts.image
    have hx' : x ∈ Complex.reCLM '' spectrum ℂ R := hImage.symm ▸ hx
    obtain ⟨z, hz, hzRe⟩ := hx'
    have hCast : z = (x : ℂ) := by
      rw [hSelf.mem_spectrum_eq_re hz]
      exact congrArg Complex.ofReal (show z.re = x from hzRe)
    exact hCast ▸ hz
  have hs := nativeShiftedInverse_spec Γ hG hNC
  have hR (y : ActualPDE.L2Space Γ) : ∃ hy : R y ∈ A.domain,
      A ⟨R y, hy⟩ - (-1 : ℂ) • R y = y := by
    simpa only [neg_one_smul, sub_neg_eq_add] using hs.1 y
  have hL (v : A.domain) : R (A v - (-1 : ℂ) • (v : ActualPDE.L2Space Γ)) = v := by
    simpa only [neg_one_smul, sub_neg_eq_add] using hs.2.1 v
  intro h
  apply bounded_resolvent_inverse_notMem_spectrum A (-1) (x : ℂ)
    (Complex.ofReal_ne_zero.mpr hx₀) R hR hL _ hxC
  change IsResolventAt A (((x⁻¹ - 1 : ℝ) : ℂ)) at h
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv, sub_eq_add_neg,
    add_comm] at h
  exact h

/-- A compact exceptional test on the original multiplier is exactly the weighted
sum of the actual reciprocal eigenspace projections. -/
theorem native_huang_exceptional_cfc_eq_spectral_sum (b : HuangMultiplier)
    (ξ : ℝ → ℝ) (hξ : ExceptionalTest ξ) :
    let R := nativeShiftedInverse Γ hG hNC
    let f := fun x : ℝ => resolventValue b x * ξ (resolventValue b x)
    cfc (p := IsSelfAdjoint) f R =
      ∑ ell ∈ actualExceptionalEnergySet Γ hG,
        ((laplaceValue b ell * ξ (laplaceValue b ell) : ℝ) : ℂ) •
          (boundedRealEigenspace R ((1 + ell)⁻¹)).starProjection := by
  intro R f
  let s := actualExceptionalEnergySet Γ hG
  let r (ell : ℝ) := (1 + ell)⁻¹
  have hSpec := ActualOperator.finite_area_noncompact_spectrum Γ hG hNC
  have hr : Injective r := fun _ _ h => add_left_cancel (inv_injective h)
  have hData (ell : ℝ) (he : ell ∈ s) : 0 ≤ ell ∧ ell < 1 / 4 := by
    rcases (mem_actualExceptionalEnergySet Γ hG ell).mp he with h | h
    · norm_num [h]
    · exact ⟨h.1.le, h.2.1⟩
  have hRead (ell : ℝ) (he : ell ∈ s) : resolventValue b (r ell) = laplaceValue b ell := by
    have hPos : 0 < 1 + ell := by linarith [(hData ell he).1]
    have hp : 0 < r ell := inv_pos.mpr hPos
    rw [resolventValue, ite_eq_left hp]
    congr 1
    dsimp [r]
    rw [inv_inv]
    ring
  have hD (x : ℝ) (hx : x ∈ s.image r) : DifferentiableAt ℝ f x := by
    obtain ⟨ell, he, rfl⟩ := Finset.mem_image.mp hx
    have hPos : 0 < r ell := inv_pos.mpr (by linarith [(hData ell he).1])
    have hV : (r ell)⁻¹ - 1 < 1 / 4 := by
      dsimp [r]
      rw [inv_inv, add_comm 1 ell, add_sub_cancel_right]
      exact (hData ell he).2
    have h := resolventValue_differentiableAt_below_quarter b (r ell) hPos hV
    exact h.mul ((hξ.1.differentiable (by simp) _).comp _ h)
  have hF (x : ℝ) (hx : x ∈ spectrum ℝ R) (hx' : x ∉ s.image r) : f x = 0 := by
    by_cases hx₀ : 0 < x
    · let ell := x⁻¹ - 1
      have he := native_shiftedInverse_energy_mem_realSpectrum Γ hG hNC hx hx₀.ne'
      have he₀ : 0 ≤ ell := hSpec.1 he
      have hQuarter : 1 / 4 ≤ ell := by
        by_contra! h
        have hel : ell ∈ s := by
          apply (mem_actualExceptionalEnergySet Γ hG ell).mpr
          rcases he₀.eq_or_lt with heq | hPos
          · exact Or.inl heq.symm
          · exact Or.inr ⟨hPos, h, (hSpec.2.2 ell h).mp he⟩
        apply hx'
        refine Finset.mem_image.mpr ⟨ell, hel, ?_⟩
        dsimp [r, ell]
        rw [show 1 + (x⁻¹ - 1) = x⁻¹ by ring, inv_inv]
      have hxV : resolventValue b x ≤ 1 := by
        rw [resolventValue, ite_eq_left hx₀]
        exact ((laplaceValue_range b _ he₀).2 hQuarter).2
      have hz : ξ (resolventValue b x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => (not_lt_of_ge hxV) (hξ.2.2 h))
      exact mul_eq_zero_of_right _ hz
    · simp [f, resolventValue, hx₀]
  rw [cfc_finite_spectral_support R (nativeShiftedInverse_selfAdjoint Γ hG hNC) (s.image r) f
    ((resolventValue_continuous b).mul (hξ.1.continuous.comp (resolventValue_continuous b))) hD hF,
    Finset.sum_image hr.injOn]
  exact Finset.sum_congr rfl (fun ell he => by simp only [f, hRead ell he, r])

end WP.V5.Spectral.HuangContinuous

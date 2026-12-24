import Papers.WP.Proof.Spectral.Huang.AmbientSource.CutoffOperator

/-! Lower bound for the positive compressed trace by its finite retained
spectral contribution. Bessel and Parseval are used on the same Hilbert
space, with the spectral square root before the physical cutoff. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open Finset

theorem basis_norm_coefficient_sum {E : Type*} {ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (basis : HilbertBasis ι ℂ E) (x : E) :
    HasSum (fun i => ‖inner ℂ x (basis i)‖^2) (‖x‖^2) := by
  have h := Complex.hasSum_re (basis.hasSum_inner_mul_inner x x)
  have hEach (i : ι) :
      (inner ℂ x (basis i) * inner ℂ (basis i) x).re = ‖inner ℂ x (basis i)‖^2 := by
    rw [← inner_conj_symm (basis i) x,RCLike.mul_conj]
    norm_cast
  have hDiag : (inner ℂ x x).re = ‖x‖^2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  simpa only [hEach,hDiag] using h

/-- A finite family of orthonormal modes fixed by the constant complement
contributes its original spectral weights times its retained squared norms. -/
theorem finite_retained_spectrum_le_positive_diagonal
    {E : Type*} {ι : Type*} {J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Fintype J] (basis : HilbertBasis ι ℂ E)
    (χ Q₀ U : E →L[ℂ] E) (hχ : IsSelfAdjoint χ) (hQ₀ : IsSelfAdjoint Q₀)
    (hU : IsSelfAdjoint U) (v : J → E) (hv : Orthonormal ℂ v)
    (weight : J → ℝ) (hWeight : ∀ j, 0 ≤ weight j)
    (hFixed : ∀ j, Q₀ (v j) = v j)
    (hEigen : ∀ j, U (v j) = (Real.sqrt (weight j) : ℂ) • v j)
    (trace : ℝ) (hTrace : HasSum (fun i => ‖U (Q₀ (χ (basis i)))‖^2) trace) :
    ∑ j, weight j*‖χ (v j)‖^2 ≤ trace := by
  let z := fun i j => weight j*‖inner ℂ (χ (v j)) (basis i)‖^2
  have hEach (i : ι) (j : J) : ‖inner ℂ (v j) (U (Q₀ (χ (basis i))))‖^2 = z i j := by
    have hInner : inner ℂ (v j) (U (Q₀ (χ (basis i)))) =
        (Real.sqrt (weight j) : ℂ)*inner ℂ (χ (v j)) (basis i) := by
      rw [← ContinuousLinearMap.adjoint_inner_left U,hU.adjoint_eq,hEigen,inner_smul_left,
        ← ContinuousLinearMap.adjoint_inner_left Q₀,hQ₀.adjoint_eq,hFixed,
        ← ContinuousLinearMap.adjoint_inner_left χ,hχ.adjoint_eq]
      simp only [Complex.conj_ofReal]
    rw [hInner,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hWeight _)]
  have hBessel (i : ι) : ∑ j, z i j ≤ ‖U (Q₀ (χ (basis i)))‖^2 := by
    simpa only [hEach] using (hv.sum_inner_products_le (s := univ) (U (Q₀ (χ (basis i)))))
  have hWeighted (j : J) : HasSum (fun i => z i j) (weight j*‖χ (v j)‖^2) :=
    (basis_norm_coefficient_sum basis (χ (v j))).mul_left (weight j)
  have hSum := hasSum_sum (s := univ) (fun j _ => hWeighted j)
  have hLe := Summable.tsum_le_tsum hBessel hSum.summable hTrace.summable
  rwa [hSum.tsum_eq,hTrace.tsum_eq] at hLe

end WP.V5.AmbientSpectral

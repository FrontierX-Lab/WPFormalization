import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Matrix.Spectrum

/-! A continuous bounded real argument of the determinant of a finite unitary
family on every set where the matrices avoid the negative unit eigenvalue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.L2Operator BigOperators CStarAlgebra Topology
open Matrix Complex Unitary Metric Set

namespace WP.V5.Stage1.RegularizedHeat

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
private theorem trace_selfAdjoint_matrix_eq_sum (A : selfAdjoint (Matrix n n ℂ)) :
    (A : Matrix n n ℂ).trace =
      ∑ i, (A.property.isHermitian.eigenvalues i : ℂ) := by
  let h := A.property.isHermitian
  let U := h.eigenvectorUnitary
  calc
    (A : Matrix n n ℂ).trace =
        (conjStarAlgAut ℂ _ U (diagonal (ofReal ∘ h.eigenvalues))).trace := by
      congr 1
      exact h.spectral_theorem
    _ = _ := by
      rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle, coe_star_mul_self U, one_mul]
      exact Matrix.trace_diagonal _

omit [Nonempty n] in
private theorem det_expUnitary_eq_exp_trace (A : selfAdjoint (Matrix n n ℂ)) :
    ((selfAdjoint.expUnitary A : unitary (Matrix n n ℂ)) : Matrix n n ℂ).det =
      Complex.exp (I * (A : Matrix n n ℂ).trace) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  let h := A.property.isHermitian
  let U := h.eigenvectorUnitary
  let F := conjStarAlgAut ℂ (Matrix n n ℂ) U
  let d : n → ℂ := fun i => I * (h.eigenvalues i : ℂ)
  have hA : I • (A : Matrix n n ℂ) = F (diagonal d) := by
    rw [h.spectral_theorem, ← map_smul]
    exact congrArg F (by rw [← Matrix.diagonal_smul]; rfl)
  have hF : Continuous F :=
    (LinearMap.continuous_of_finiteDimensional F.toAlgEquiv.toLinearMap)
  let D : (n → ℂ) →ₐ[ℂ] Matrix n n ℂ := Matrix.diagonalAlgHom ℂ
  have hD : Continuous D := LinearMap.continuous_of_finiteDimensional D.toLinearMap
  rw [selfAdjoint.expUnitary_coe, hA, ← NormedSpace.map_exp F hF,
    show diagonal d = D d from rfl, ← NormedSpace.map_exp D hD]
  change (F (diagonal (NormedSpace.exp d))).det = _
  have hDet (B : Matrix n n ℂ) : (F B).det = B.det := by
    change (conjStarAlgAut ℂ _ U B).det = _
    rw [conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul]
    have hU := congrArg Matrix.det (coe_star_mul_self U)
    rw [Matrix.det_mul, Matrix.det_one] at hU
    calc
      (U : Matrix n n ℂ).det * B.det * (star (U : Matrix n n ℂ)).det =
          B.det * ((star (U : Matrix n n ℂ)).det * (U : Matrix n n ℂ).det) := by ring
      _ = _ := by rw [hU, mul_one]
  rw [hDet, Matrix.det_diagonal, trace_selfAdjoint_matrix_eq_sum, Finset.mul_sum,
    Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

private theorem abs_trace_re_le_card_mul_norm (A : selfAdjoint (Matrix n n ℂ)) :
    |(A : Matrix n n ℂ).trace.re| ≤ (Fintype.card n : ℝ) * ‖A‖ := by
  rw [trace_selfAdjoint_matrix_eq_sum, Complex.re_sum]
  simp only [Complex.ofReal_re]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : n, ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact spectrum.norm_le_norm_of_mem (A.property.isHermitian.eigenvalues_mem_spectrum_real i)
    _ = _ := by simp [nsmul_eq_mul]

/-- Away from the negative unit eigenvalue, the determinant of a finite
continuous unitary family has a continuous argument bounded by its size. -/
theorem exists_unitary_determinant_argument_on {X : Type*} [TopologicalSpace X]
    (U : X → unitary (Matrix n n ℂ)) (K : Set X) (hU : ContinuousOn U K)
    (hGap : ∀ x ∈ K, (-1 : ℂ) ∉ spectrum ℂ (U x : Matrix n n ℂ)) :
    ∃ θ : X → ℝ, ContinuousOn θ K ∧ ∀ x ∈ K,
      |θ x| ≤ (Fintype.card n : ℝ) * Real.pi ∧
        Complex.exp (I * (θ x : ℂ)) = (U x : Matrix n n ℂ).det := by
  let a (x : X) := Unitary.argSelfAdjoint (U x)
  let θ (x : X) := (a x : Matrix n n ℂ).trace.re
  have hNorm (x : X) (hx : x ∈ K) : ‖(U x : Matrix n n ℂ)-1‖ < 2 :=
    (Unitary.norm_sub_one_lt_two_iff (U x).property).2 (hGap x hx)
  have hSource : MapsTo U K (ball (1 : unitary (Matrix n n ℂ)) 2) := by
    intro x hx
    simpa [mem_ball,Subtype.dist_eq,dist_eq_norm] using hNorm x hx
  have hA : ContinuousOn a K :=
    Unitary.openPartialHomeomorph.continuousOn_toFun.comp hU hSource
  have hTrace : Continuous (fun B : Matrix n n ℂ => B.trace.re) := by
    apply Complex.continuous_re.comp
    exact LinearMap.continuous_of_finiteDimensional (Matrix.traceLinearMap n ℂ ℂ)
  refine ⟨θ,hTrace.comp_continuousOn (continuous_subtype_val.comp_continuousOn hA),?_⟩
  intro x hx
  refine ⟨(abs_trace_re_le_card_mul_norm (a x)).trans
    (mul_le_mul_of_nonneg_left (Unitary.norm_argSelfAdjoint_le_pi (U x)) (Nat.cast_nonneg _)),?_⟩
  have hReal : ((θ x : ℝ) : ℂ) = (a x : Matrix n n ℂ).trace := by
    dsimp [θ]
    rw [trace_selfAdjoint_matrix_eq_sum,Complex.re_sum]
    push_cast
    simp
  rw [hReal, ← det_expUnitary_eq_exp_trace, expUnitary_argSelfAdjoint (hNorm x hx)]

end WP.V5.Stage1.RegularizedHeat

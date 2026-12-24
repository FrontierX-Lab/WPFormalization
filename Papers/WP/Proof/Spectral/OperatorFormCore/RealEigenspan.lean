import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The algebra of the strict low-eigenvalue span on the same partial operator. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators

namespace WP.V5.Spectral.OperatorFormCore

open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof (mem_eigenspace_iff)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral span on the literal operator domain. -/
def realEigenspan (A : H →ₗ.[ℂ] H) (S : Set ℝ) : Submodule ℂ A.domain :=
  ⨆ lam : S, LinearMap.ker (A.toFun - (lam.val : ℂ) • A.domain.subtype)

private theorem operator_eigenspaces_orthogonal (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {lam mu : ℝ} (hNe : lam ≠ mu) (u v : A.domain)
    (hu : A u = (lam : ℂ) • (u : H)) (hv : A v = (mu : ℂ) • (v : H)) :
    inner ℂ (u : H) (v : H) = 0 := by
  have hFormal : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have h := hFormal u v
  change inner ℂ (A u) (v : H) = inner ℂ (u : H) (A v) at h
  rw [hu, hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero,
    ← sub_mul, ← Complex.ofReal_sub] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hNe))

/-- Distinct real modes in a finite-dimensional span already force their
parameter set to be finite, independently of any multiplicity bound. -/
theorem finite_of_finiteDimensional_realEigenspan
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (S : Set ℝ)
    (hS : ∀ lam ∈ S, IsEigenvalue A lam) [FiniteDimensional ℂ (realEigenspan A S)] :
    S.Finite := by
  classical
  have hVec (lam : S) : ∃ u : A.domain, (u : H) ≠ 0 ∧ A u = (lam.val : ℂ) • (u : H) := by
    have hNonzero := hS lam.val lam.property
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
    obtain ⟨hd, he⟩ := (mem_eigenspace_iff A lam.val x).mp hx
    exact ⟨⟨x, hd⟩, hx0, he⟩
  choose u hu₀ huA using hVec
  let a (lam : S) : ℂ := ((‖(u lam : H)‖⁻¹ : ℝ) : ℂ)
  let v (lam : S) : H := a lam • (u lam : H)
  have hUnit (lam : S) : ‖v lam‖ = 1 := by
    rw [show v lam = a lam • (u lam : H) from rfl, norm_smul]
    have hPos : 0 < ‖(u lam : H)‖ := norm_pos_iff.mpr (hu₀ lam)
    change ‖((‖(u lam : H)‖⁻¹ : ℝ) : ℂ)‖ * ‖(u lam : H)‖ = 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hPos.le),
      inv_mul_cancel₀ hPos.ne']
  have hOrth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro lam mu
    by_cases h : lam = mu
    · subst mu
      simp [inner_self_eq_norm_sq_to_K, hUnit]
    · have he := operator_eigenspaces_orthogonal A hA (Subtype.val_injective.ne h) _ _ (huA lam) (huA mu)
      rw [ite_eq_right h]
      change inner ℂ (a lam • (u lam : H)) (a mu • (u mu : H)) = 0
      rw [inner_smul_left, inner_smul_right, he, mul_zero, mul_zero]
  let W := realEigenspan A S
  let w (lam : S) : W := ⟨a lam • u lam, by
    apply Submodule.smul_mem
    exact (le_iSup (fun mu : S => LinearMap.ker
      (A.toFun - (mu.val : ℂ) • A.domain.subtype)) lam) (by
        rw [LinearMap.mem_ker]
        exact sub_eq_zero.mpr (huA lam))⟩
  let F : W →ₗ[ℂ] H := A.domain.subtype.comp W.subtype
  have hw : LinearIndependent ℂ w := hOrth.linearIndependent.of_comp F
  exact Set.finite_coe_iff.mp hw.finite


omit [CompleteSpace H] in
/-- On a finite sum, off-diagonal vanishing leaves the exact diagonal pairing. -/
private theorem inner_sum_eq_diagonal {I : Type*} (s : Finset I) (f g : I → H)
    (h : ∀ i j, i ≠ j → inner ℂ (f i) (g j) = 0) :
    inner ℂ (∑ i ∈ s, f i) (∑ i ∈ s, g i) = ∑ i ∈ s, inner ℂ (f i) (g i) := by
  classical
  simp only [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_eq_single_of_mem i hi (fun j _ hji => h j i hji)

/-- Every nonzero vector of the strict spectral span has energy strictly
below the chosen threshold on the original operator graph. -/
theorem realEigenspan_energy_lt
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (S : Set ℝ) (q : ℝ)
    (hS : ∀ lam ∈ S, lam < q) {u : A.domain}
    (hu : u ∈ realEigenspan A S) (hU : u ≠ 0) :
    (inner ℂ (u : H) (A u)).re < q * ‖(u : H)‖ ^ 2 := by
  classical
  obtain ⟨f, hf, hu⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun lam : S => LinearMap.ker (A.toFun - (lam.val : ℂ) • A.domain.subtype)) u).mp hu
  let s := f.support
  let x (i : S) : H := (f i : H)
  let y (i : S) : H := (i.val : ℂ) • x i
  have hY (i : S) : A (f i) = y i := sub_eq_zero.mp (LinearMap.mem_ker.mp (hf i))
  have huv : (u : H) = ∑ i ∈ s, x i := by
    rw [← hu]
    exact map_sum A.domain.subtype (fun i => f i) s
  have hAv : A u = ∑ i ∈ s, y i := by
    rw [← hu]
    change A.toFun (∑ i ∈ s, f i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => hY i)
  have hOx (i j : S) (hij : i ≠ j) : inner ℂ (x i) (x j) = 0 :=
    operator_eigenspaces_orthogonal A hA (Subtype.val_injective.ne hij) (f i) (f j)
      (hY i) (hY j)
  have hOy (i j : S) (hij : i ≠ j) : inner ℂ (x i) (y j) = 0 := by
    rw [show y j = (j.val : ℂ) • x j from rfl, inner_smul_right, hOx i j hij, mul_zero]
  have hSelf (z : H) : (inner ℂ z z).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  have hMass : ‖(u : H)‖ ^ 2 = ∑ i ∈ s, ‖x i‖ ^ 2 := by
    rw [← hSelf, huv, inner_sum_eq_diagonal s x x hOx]
    change Complex.reCLM _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => hSelf (x i))
  have hEnergy : (inner ℂ (u : H) (A u)).re = ∑ i ∈ s, i.val * ‖x i‖ ^ 2 := by
    rw [huv, hAv, inner_sum_eq_diagonal s x y hOy]
    change Complex.reCLM _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (inner ℂ (x i) ((i.val : ℂ) • x i)).re = _
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hSelf,
      zero_mul, sub_zero]
  have hs : s.Nonempty := by
    by_contra! he
    have hZero : f = 0 := Finsupp.support_eq_empty.mp he
    apply hU
    rw [← hu, hZero]
    exact Finsupp.sum_zero_index
  obtain ⟨i₀, hi₀⟩ := hs
  have hxi : x i₀ ≠ 0 := by
    intro hx
    exact (Finsupp.mem_support_iff.mp hi₀) (Subtype.ext hx)
  rw [hEnergy, hMass, Finset.mul_sum]
  exact Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_right (hS i.val i.property).le (sq_nonneg _))
    ⟨i₀, hi₀, mul_lt_mul_of_pos_right (hS i₀.val i₀.property) (sq_pos_of_pos (norm_pos_iff.mpr hxi))⟩

end WP.V5.Spectral.OperatorFormCore

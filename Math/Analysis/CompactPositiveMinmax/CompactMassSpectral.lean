module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section

noncomputable section
set_option autoImplicit false
open Filter Function Module.End Set Submodule
open scoped InnerProductSpace

namespace WP.Analysis.CompactMinmax

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem closed_eigenspace (R : H →L[ℝ] H) (a : ℝ) :
    IsClosed (eigenspace R.toLinearMap a : Set H) := by
  have he : (eigenspace R.toLinearMap a : Set H) = {x | R x = a • x} := by
    ext x
    exact mem_eigenspace_iff
  rw [he]
  exact isClosed_eq R.continuous (continuous_const.smul continuous_id)

/-- Choose an orthonormal basis from the actual eigenspaces of a compact
symmetric operator. The density comes from the compact spectral theorem. -/
theorem compact_symmetric_has_eigenbasis (R : H →L[ℝ] H) (hComp : IsCompactOperator R)
    (hSymm : R.toLinearMap.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ H) (μ : ι → ℝ), ∀ i, R (b i) = μ i • b i := by
  classical
  let E (a : ℝ) := eigenspace R.toLinearMap a
  have hLocal (a : ℝ) : ∃ w : Set (E a), Nonempty (HilbertBasis w ℝ (E a)) := by
    letI : CompleteSpace (E a) := (closed_eigenspace R a).completeSpace_coe
    obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := E a)
    exact ⟨w, ⟨b⟩⟩
  choose w hb using hLocal
  let b (a : ℝ) : HilbertBasis (w a) ℝ (E a) := Classical.choice (hb a)
  let ι := Σ a : ℝ, w a
  let basisVector (i : ι) : H := (b i.1 i.2 : E i.1).val
  have hON : Orthonormal ℝ basisVector :=
    hSymm.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal (fun a => (b a).orthonormal)
  let P := span ℝ (range basisVector)
  have hIncl : (⨆ a, E a) ≤ P.topologicalClosure := by
    apply iSup_le
    intro a x hx
    have hSum := ((b a).hasSum_repr (⟨x, hx⟩ : E a)).mapL (E a).subtypeL
    change x ∈ closure (P : Set H)
    refine mem_closure_of_tendsto hSum (Eventually.of_forall ?_)
    intro F
    have hTerm (j : w a) :
        (E a).subtypeL ((b a).repr (⟨x, hx⟩ : E a) j • b a j) ∈ P := by
      rw [map_smul]
      apply P.smul_mem
      exact subset_span ⟨⟨a, j⟩, rfl⟩
    exact P.sum_mem (fun j _ => hTerm j)
  have hOrth : Pᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure P]
    apply eq_bot_iff.mpr
    exact (Submodule.orthogonal_le hIncl).trans_eq
      (R.orthogonalComplement_iSup_eigenspaces_eq_bot hComp hSymm)
  let B := HilbertBasis.mkOfOrthogonalEqBot hON hOrth
  refine ⟨ι, B, Sigma.fst, fun i => ?_⟩
  rw [show B i = basisVector i from congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hON hOrth) i]
  exact mem_eigenspace_iff.mp (b i.1 i.2).property

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A dense compact contraction from the form space gives the spectral
directions and their form pairings, with the shift by one represented exactly. -/
theorem compact_mass_has_shifted_form_basis (j : V →L[ℝ] H) (hComp : IsCompactOperator j)
    (hDense : DenseRange j) (hJ : ‖j‖ ≤ 1) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℝ H) (w : ι → V) (a : ι → ℝ),
      (∀ i, j (w i) = b i) ∧ (∀ i, 0 ≤ a i) ∧
      ∀ i v, ⟪w i, v⟫_ℝ = (a i + 1) * ⟪b i, j v⟫_ℝ := by
  let R := j ∘L j.adjoint
  have hR : IsCompactOperator R := hComp.comp_clm j.adjoint
  have hSymm : R.toLinearMap.IsSymmetric := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    change (j.comp j.adjoint).adjoint = j.comp j.adjoint
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hClosure : j.range.topologicalClosure = ⊤ := by
    apply SetLike.coe_injective
    change closure (range j) = univ
    exact hDense.closure_eq
  have hAdjKer : j.adjoint.ker = ⊥ := by
    rw [← j.orthogonal_range, ← Submodule.orthogonal_closure, hClosure, Submodule.top_orthogonal_eq_bot]
  have hKer : R.ker = ⊥ := (j.ker_self_comp_adjoint).trans hAdjKer
  obtain ⟨ι, B, μ, hEigen⟩ := compact_symmetric_has_eigenbasis R hR hSymm
  have hNorm (i : ι) : ‖B i‖ = 1 := B.orthonormal.1 i
  have hInner (i : ι) : ⟪B i, B i⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hNorm, one_pow]
  have hMuNonzero (i : ι) : μ i ≠ 0 := by
    intro h
    have hz : B i ∈ R.ker := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hEigen, h, zero_smul]
    rw [hKer, Submodule.mem_bot] at hz
    simpa [hz] using hNorm i
  have hMu (i : ι) : μ i = ‖j.adjoint (B i)‖ ^ 2 := by
    have h := j.adjoint_inner_left (j.adjoint (B i)) (B i)
    change ⟪j.adjoint (B i), j.adjoint (B i)⟫_ℝ = ⟪B i, R (B i)⟫_ℝ at h
    rw [real_inner_self_eq_norm_sq, hEigen, real_inner_smul_right, hInner, mul_one] at h
    exact h.symm
  have hPos (i : ι) : 0 < μ i := by
    have hnn : 0 ≤ μ i := by rw [hMu]; exact sq_nonneg _
    exact lt_of_le_of_ne hnn (hMuNonzero i).symm
  have hLe (i : ι) : μ i ≤ 1 := by
    have h := j.adjoint.le_opNorm (B i)
    rw [ContinuousLinearMap.adjoint.norm_map, hNorm, mul_one] at h
    rw [hMu]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h.trans hJ) 2).trans_eq (one_pow 2)
  refine ⟨ι, B, fun i => (μ i)⁻¹ • j.adjoint (B i), fun i => (μ i)⁻¹ - 1, ?_, ?_, ?_⟩
  · intro i
    rw [map_smul]
    change (μ i)⁻¹ • R (B i) = B i
    rw [hEigen, smul_smul, inv_mul_cancel₀ (hMuNonzero i), one_smul]
  · intro i
    rw [sub_nonneg, ← one_div]
    exact (le_div_iff₀ (hPos i)).mpr (by simpa using hLe i)
  · intro i v
    rw [real_inner_smul_left, j.adjoint_inner_left, sub_add_cancel]

end WP.Analysis.CompactMinmax

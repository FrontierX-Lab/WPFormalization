import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTensorEquivalence

/-! Scalar change on Proj, including arbitrary nonflat extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table MvPolynomial

variable {m r : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    {S : Type} [CommRing S] [Algebra ℂ S]
    {p : Coord (weight m r) none →ₐ[ℂ] R}
    {q : Coord (weight m r) none →ₐ[ℂ] S}
    [Algebra R S] (hf : ∀ i, algebraMap R S (p i) = q i)

attribute [local instance] standardGrading
namespace Transport

open scoped TensorProduct
local notation "f" => algebraMap R S

theorem grade_map (n : ℕ) (x : S ⊗[R] Fibre p)
    (hx : x ∈ (grade p n).baseChange S) : equiv hf x ∈ grade q n := by
  rw [Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨y, hy, rfl⟩ := ha
    change equiv hf (1 ⊗ₜ[R] y) ∈ _
    rw [equiv_apply]
    exact change_grade f hf y hy
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul s a _ ha => rw [map_smul]; exact Submodule.smul_mem _ s ha

theorem grade_reverse (n : ℕ) (x : Fibre q) (hx : x ∈ grade q n) :
    (equiv hf).symm x ∈ (grade p n).baseChange S := by
  let e := (equiv hf).symm
  let b := pieceBasis q n
  have h : ∀ z, e (b z).val ∈ (grade p n).baseChange S := by
    intro z
    let w : Σ j, Monomial (weight m r) j := ⟨n,z⟩
    have h₁ : fullBasis q w = (b z).val :=
      congrFun (DirectSum.IsInternal.collectedBasis_coe
        (DirectSum.Decomposition.isInternal _) (pieceBasis q)) w
    have h₂ : fullBasis p w ∈ grade p n := by
      rw [fullBasis_apply]
      exact term_mem _ _ _
    have he : e (b z).val = 1 ⊗ₜ[R] (fullBasis p w) := by
      apply (equiv hf).injective
      rw [equiv_apply, change_basis, h₁]
      exact (equiv hf).apply_symm_apply _
    rw [he, Submodule.baseChange_eq_span]
    exact Submodule.subset_span ⟨_, h₂, rfl⟩
  let y : grade q n := ⟨x,hx⟩
  have he := congrArg (grade q n).subtype (b.sum_repr y)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at he
  change e y.val ∈ _
  rw [← he, map_sum]
  exact Submodule.sum_mem _ fun z _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (h z)

theorem grade_iff_equiv (n : ℕ) (x : S ⊗[R] Fibre p) :
    equiv hf x ∈ grade q n ↔ x ∈ (grade p n).baseChange S := by
  refine ⟨fun hx => ?_, grade_map hf n x⟩
  simpa only [AlgEquiv.symm_apply_apply] using grade_reverse hf n _ hx

def projIso : Proj (fun n => (grade p n).baseChange S) ≅ curve q :=
  projectiveIsoOfDegreeAgreement (equiv hf).toRingEquiv (grade_iff_equiv hf)

theorem projIso_over : (projIso hf).hom ≫ ground q =
    gradedProjToCoefficients (fun n => (grade p n).baseChange S) :=
  gradedProjAlgebraEquiv_over (equiv hf) (grade_iff_equiv hf)

end Transport


end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

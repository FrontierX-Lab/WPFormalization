import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechInvariantOverlapGrading
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedTransitionIso

/-! The original overlap transition agrees on the actual invariant Proj
after extending its graded algebra to the common affine coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Module.Flat R S]
    (D : Datum (R := R) (S := S) (A := A)) (G : ℕ → Submodule S A) [GradedAlgebra G]
    (hD : ∀ n ⦃a : A⦄, a ∈ G n →
      D.toDescent.coaction a ∈ ((G n).restrictScalars R).baseChange S)

local notation "I" => D.toDescent.invariantGrade G
local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "leftGrade" => (fun n => Submodule.baseChange Pair (G n))
local notation "rightGrade" => (fun n => Submodule.baseChange Pair₂ (G n))

/-- Extending the invariant Proj coefficients to either original leg
gives its actual projective overlap comparison. -/
def invariantOverlapProjIso
    (K : Type) [CommRing K] [Algebra R K] [Algebra S K] [IsScalarTower R S K] :
    let := D.toDescent.invariantGradedAlgebra G hD
    Proj (fun n => (I n).baseChange K) ≅ Proj (fun n => (G n).baseChange K) := by
  let := D.toDescent.invariantGradedAlgebra G hD
  exact projectiveIsoOfDegreeAgreement (invariantOverlapEquiv D K).toRingEquiv
    (invariantOverlapEquiv_mem_grade D G K hD)

private theorem projectiveIsoOfDegreeAgreement_congr
    {C E : Type} [CommRing C] [CommRing E]
    {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ C] [Algebra R₂ E]
    {U : ℕ → Submodule R₁ C} {V : ℕ → Submodule R₂ E} [GradedAlgebra U] [GradedAlgebra V]
    (e f : C ≃+* E) (he : ∀ n x, e x ∈ V n ↔ x ∈ U n)
    (hf : ∀ n x, f x ∈ V n ↔ x ∈ U n) (h : e = f) :
    projectiveIsoOfDegreeAgreement e he = projectiveIsoOfDegreeAgreement f hf := by
  subst f
  rfl

/-- The actual graded overlap identifies the projective comparisons
from the invariant algebra in the two original affine legs. -/
theorem invariantOverlapProjIso_comp
    (comparison : (Pair ⊗[S] A) ≃ₐ[R] (Pair₂ ⊗[S] A))
    (hT : D.transition = normalizedOverlapTransition comparison)
    (he : ∀ k : Pair, comparison (algebraMap Pair (Pair ⊗[S] A) k) =
      algebraMap Pair₂ (Pair₂ ⊗[S] A) (show Pair₂ from k))
    (hGrade : ∀ n x, comparison x ∈ rightGrade n ↔ x ∈ leftGrade n) :
    let := D.toDescent.invariantGradedAlgebra G hD
    invariantOverlapProjIso D G hD Pair ≪≫
      projectiveIsoOfDegreeAgreement comparison.toRingEquiv hGrade =
        invariantOverlapProjIso D G hD Pair₂ := by
  let := D.toDescent.invariantGradedAlgebra G hD
  have hRing : (invariantOverlapEquiv D Pair).toRingEquiv.trans comparison.toRingEquiv =
      (invariantOverlapEquiv D Pair₂).toRingEquiv := by
    have h := overlapComparison_comp_invariantOverlapMap D comparison hT he
    rw [← invariantOverlapEquiv_toAlgHom, ← invariantOverlapEquiv_toAlgHom] at h
    apply RingEquiv.ext
    intro x
    exact AlgHom.congr_fun h x
  unfold invariantOverlapProjIso
  rw [← projectiveIsoOfDegreeAgreement_trans]
  exact projectiveIsoOfDegreeAgreement_congr _ _ _ _ hRing

end WP.AlgebraicGeometry.AffineDescent.AffineCech

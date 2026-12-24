import Papers.WP.Proof.AlgebraicGeometry.AffineGradedProjEffectiveDescent
import Papers.WP.Proof.AlgebraicGeometry.GradedProjMapComparison

/-! The first projection of the original invariant Proj recovery is
induced by the literal inclusion of the actual invariant algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineAlgebraDescentDatum

variable {R S A : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
  [Module.Flat R S] (D : AffineAlgebraDescentDatum R S A)
  (G : ℕ → Submodule S A) [GradedAlgebra G]
  (hD : ∀ n ⦃a : A⦄, a ∈ G n → D.coaction a ∈ ((G n).restrictScalars R).baseChange S)

local notation "I" => D.invariantGrade G
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))

private def invariantGradeInclusion : I →+*ᵍ G where
  toRingHom := D.invariant.val.toRingHom
  map_mem h := h

set_option maxHeartbeats 450000 in
-- Degreewise scalar recovery puts every homogeneous element in the generated ideal.
private theorem invariantGradeInclusion_irrelevant :
    let := D.invariantGradedAlgebra G hD
    HomogeneousIdeal.irrelevant G ≤
      (HomogeneousIdeal.irrelevant I).map (invariantGradeInclusion D G) := by
  let := D.invariantGradedAlgebra G hD
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn x hx
  change x ∈ G n at hx
  have h : D.effective.symm x ∈ (I n).baseChange S :=
    (D.effective_mem_invariantGrade G hD n (D.effective.symm x)).mp (by simpa only
      [AlgEquiv.apply_symm_apply] using hx)
  obtain ⟨z, hz⟩ := h
  let J := Ideal.map (invariantGradeInclusion D G : D.invariant →+* A)
    (HomogeneousIdeal.irrelevant I).toIdeal
  have hZ (w : S ⊗[R] I n) : D.effective ((I n).subtype.baseChange S w) ∈ J := by
    induction w using TensorProduct.inductionOn with
    | add w v hw hv => simpa only [map_add] using Ideal.add_mem J hw hv
    | tmul s b =>
      change D.effective (s ⊗ₜ[R] (b : D.invariant)) ∈ J
      rw [D.effective_tmul, Algebra.smul_def]
      exact J.mul_mem_left _ (Ideal.mem_map_of_mem _
        (HomogeneousIdeal.mem_irrelevant_of_mem I hn b.2))
  have hz' : D.effective ((I n).subtype.baseChange S z) = x :=
    (congrArg D.effective hz).trans (D.effective.apply_symm_apply x)
  exact hz' ▸ hZ z

/-- The literal map from the original Proj to the recovered invariant
Proj, given by the inclusion that preserves each original degree. -/
def invariantProjProjection :
    let := D.invariantGradedAlgebra G hD
    Proj G ⟶ Proj I := by
  let := D.invariantGradedAlgebra G hD
  exact Proj.map (invariantGradeInclusion D G) (invariantGradeInclusion_irrelevant D G hD)

/-- The first projection of the genuine Cartesian recovery is the
actual graded map on Proj induced by the invariant ring inclusion. -/
theorem invariantProjPullbackIso_allDegrees_inv_fst :
    let := D.invariantGradedAlgebra G hD
    (D.invariantProjPullbackIso_allDegrees G hD).inv ≫ pullback.fst (gradedProjToCoefficients I) u =
      invariantProjProjection D G hD := by
  let := D.invariantGradedAlgebra G hD
  let h := gradedProjScalarChange_isPullback_allDegrees (S := S) I
  let e := D.effective
  let he := D.effective_mem_invariantGrade G hD
  change ((projectiveIsoOfDegreeAgreement e.toRingEquiv he).inv ≫ h.isoPullback.hom) ≫
      pullback.fst (gradedProjToCoefficients I) u = _
  rw [Category.assoc, h.isoPullback_hom_fst, gradedProjAlgebraEquiv_inv]
  unfold gradedProjScalarChange invariantProjProjection
  rw [← Proj.map_comp]
  apply gradedProjMap_eq
  intro x
  change D.effective ((1 : S) ⊗ₜ[R] x) = (x : A)
  rw [D.effective_tmul, one_smul]

end WP.AlgebraicGeometry.AffineDescent.AffineAlgebraDescentDatum

import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedPolynomialBaseChange
import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedTransitionIso

/-! Arbitrary coefficient change on the same actual weighted projective space is Cartesian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal MvPolynomial
open WP.AlgebraicGeometry
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S] {ι : Type} (w : ι → ℕ)

private abbrev G := weightedHomogeneousSubmodule R w
private abbrev H := weightedHomogeneousSubmodule S w
private abbrev T (d : ℕ) := (G R w d).baseChange S
local instance gGraded : GradedAlgebra (G R w) := weightedGradedAlgebra R w
local instance hGraded : GradedAlgebra (H S w) := weightedGradedAlgebra S w

private abbrev E := MvPolynomial.algebraTensorAlgEquiv (σ := ι) R S
private abbrev D := actualWeightedPolynomialBaseChange_mem_iff R S w
private abbrev Q : Proj (T R S w) ≅ Proj (H S w) :=
  projectiveIsoOfDegreeAgreement (E R S (ι := ι)).toRingEquiv (D R S w)

/-- The actual scheme morphism obtained by changing only coefficients. -/
def actualWeightedProjectiveScalarMap : Proj (H S w) ⟶ Proj (G R w) :=
  (Q R S w).inv ≫ gradedProjScalarChange (S := S) (G R w)

/-- This literal scalar map is the Cartesian base change of the original
weighted projective space, over any original coefficient ring morphism. -/
theorem actualWeightedProjectiveScalarMap_isPullback :
    IsPullback (actualWeightedProjectiveScalarMap R S w) (gradedProjToCoefficients (H S w))
      (gradedProjToCoefficients (G R w)) (Spec.algebraMap R S) := by
  have hQ : (Q R S w).hom ≫ gradedProjToCoefficients (H S w) =
      gradedProjToCoefficients (T R S w) := by
    exact projectiveIsoOfDegreeAgreement_over (E R S (ι := ι)).toRingEquiv (D R S w)
      (algebraMap S (T R S w 0)) (algebraMap S (H S w 0)) (fun x => (E R S (ι := ι)).commutes x)
  refine (gradedProjScalarChange_isPullback_allDegrees (S := S) (G R w)).of_iso
    (Q R S w) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [actualWeightedProjectiveScalarMap]
  · simpa only [Iso.refl_hom, Category.comp_id] using hQ.symm
  · simp
  · simp

private def tensorCoordinates : T R S w →+*ᵍ H S w where
  toRingHom := (E R S (ι := ι)).toRingEquiv.toRingHom
  map_mem hx := (D R S w _ _).mpr hx

private theorem tensorCoordinates_irrelevant :
    HomogeneousIdeal.irrelevant (H S w) ≤
      (HomogeneousIdeal.irrelevant (T R S w)).map (tensorCoordinates R S w) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn p hp
  change p ∈ H S w n at hp
  have hx : (E R S (ι := ι)).symm p ∈ T R S w n :=
    (D R S w n _).mp (by simpa only [AlgEquiv.apply_symm_apply] using hp)
  have h := Ideal.mem_map_of_mem (tensorCoordinates R S w).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem (T R S w) hn hx)
  exact (E R S (ι := ι)).apply_symm_apply p ▸ h

/-- The polynomial coefficient action of the same scalar morphism. -/
def actualWeightedProjectiveGradedCoefficients : G R w →+*ᵍ H S w where
  toRingHom := MvPolynomial.map (algebraMap R S)
  map_mem := actualWeightedPolynomial_map_mem R S w

omit [Algebra R S] in
private theorem graded_map_congr {f g : G R w →+*ᵍ H S w}
    (hf : HomogeneousIdeal.irrelevant (H S w) ≤ (HomogeneousIdeal.irrelevant (G R w)).map f)
    (hg : HomogeneousIdeal.irrelevant (H S w) ≤ (HomogeneousIdeal.irrelevant (G R w)).map g)
    (h : f = g) : Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

/-- The Cartesian scalar morphism uses the original coefficient map on the polynomial charts. -/
theorem actualWeightedProjectiveScalarMap_eq_ProjMap :
    ∃ h : HomogeneousIdeal.irrelevant (H S w) ≤
        (HomogeneousIdeal.irrelevant (G R w)).map
          (actualWeightedProjectiveGradedCoefficients R S w),
      actualWeightedProjectiveScalarMap R S w =
        Proj.map (actualWeightedProjectiveGradedCoefficients R S w) h := by
  let f := gradedProjScalarMap (S := S) (G R w)
  let g := tensorCoordinates R S w
  let hg := tensorCoordinates_irrelevant R S w
  have hf : HomogeneousIdeal.irrelevant (T R S w) ≤
      (HomogeneousIdeal.irrelevant (G R w)).map f :=
    by
      apply toIdeal_le_toIdeal_iff.mp
      rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
      intro n hn x hx
      change x ∈ (G R w n).baseChange S at hx
      rw [Submodule.baseChange_eq_span] at hx
      let J := (HomogeneousIdeal.irrelevant (G R w)).toIdeal.map f.toRingHom
      change x ∈ J
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, hp, rfl⟩ := hx
        exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem (G R w) hn hp)
      | zero => exact J.zero_mem
      | add x y _ _ hx hy => exact J.add_mem hx hy
      | smul s x _ hx =>
        rw [Algebra.smul_def]
        exact J.mul_mem_left _ hx
  have he : g.comp f = actualWeightedProjectiveGradedCoefficients R S w := by
    apply GradedRingHom.ext
    intro x
    change E R S ((1 : S) ⊗ₜ[R] x) = MvPolynomial.map (algebraMap R S) x
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
  have hIg := HomogeneousIdeal.irrelevant_le_map_comp hf hg
  refine ⟨he ▸ hIg, ?_⟩
  change Proj.map g hg ≫ Proj.map f hf = _
  rw [← Proj.map_comp f g hf hg]
  exact graded_map_congr R S w hIg _ he

end WP.AlgebraicGeometry.MarkedCurves

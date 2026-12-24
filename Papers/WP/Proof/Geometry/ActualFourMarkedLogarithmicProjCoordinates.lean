import Papers.WP.Proof.AlgebraicGeometry.GradedProjScalarPullback
import Papers.WP.Proof.Geometry.Node.OriginalMarkedCartierCharts
import Papers.WP.Proof.Geometry.Node.OriginalMarkedIdealSheaf
import Mathlib.Tactic.Abel

/-! The literal affine scalar presentation of an original marked conic
and the three degree-one homogeneous logarithmic coordinates. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry WP.Geometry.OriginalMarkedCartier
open scoped TensorProduct WP.Geometry.ProjectiveSmoothing

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private abbrev S := markedBaseRing K
private abbrev R := ProjectiveSmoothing.Base K
private abbrev A := ProjectiveSmoothing.CoordinateRing K

private abbrev changedGrading (d : ℕ) := ((ProjectiveSmoothing.grading K) d).baseChange (S K)

private abbrev changedProjection :
    Proj (changedGrading K) ⟶ ProjectiveSmoothing.totalScheme K :=
  gradedProjScalarChange (S := S K) (ProjectiveSmoothing.grading K)

private abbrev changedGround :
    Proj (changedGrading K) ⟶ Spec (CommRingCat.of (S K)) :=
  gradedProjToCoefficients (changedGrading K)

private theorem originalMarkedProjSquare :
    IsPullback (ProjectiveMarkedSmoothing.toTotal K)
      (ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom)
      (ProjectiveSmoothing.structureMorphism K)
      (Spec.map (CommRingCat.ofHom (algebraMap (R K) (S K)))) := by
  let h := IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K)
    (ProjectiveMarkedSmoothing.baseEmbedding K)
  apply h.of_iso (Iso.refl _) (Iso.refl _) (markedBaseIso K) (Iso.refl _)
  · simp [ProjectiveMarkedSmoothing.toTotal]
  · simp [ProjectiveMarkedSmoothing.structureMorphism]
  · simp
  · simp only [Iso.refl_hom, Category.comp_id, ← markedBaseIso_inv_base, Iso.hom_inv_id_assoc]

private theorem changedMarkedProjSquare :
    IsPullback (changedProjection K) (changedGround K) (ProjectiveSmoothing.structureMorphism K)
      (Spec.map (CommRingCat.ofHom (algebraMap (R K) (S K)))) :=
  gradedProjScalarChange_isPullback_allDegrees (S := S K) (ProjectiveSmoothing.grading K)

/-- The actual marked conic is the original degree-one projective model
with its true collision divisor inverted in the coefficient ring. -/
def actualMarkedLogarithmicProjIso : ProjectiveMarkedSmoothing.Family K ≅ Proj (changedGrading K) :=
  (originalMarkedProjSquare K).isoPullback ≪≫ (changedMarkedProjSquare K).isoPullback.symm

@[reassoc] theorem actualMarkedLogarithmicProjIso_total :
    (actualMarkedLogarithmicProjIso K).hom ≫ changedProjection K =
      ProjectiveMarkedSmoothing.toTotal K := by
  rw [actualMarkedLogarithmicProjIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    (changedMarkedProjSquare K).isoPullback_inv_fst,
    (originalMarkedProjSquare K).isoPullback_hom_fst]

@[reassoc] theorem actualMarkedLogarithmicProjIso_ground :
    (actualMarkedLogarithmicProjIso K).hom ≫ changedGround K =
      ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom := by
  rw [actualMarkedLogarithmicProjIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    (changedMarkedProjSquare K).isoPullback_inv_snd,
    (originalMarkedProjSquare K).isoPullback_hom_snd]

private abbrev markedCoordinateRing := S K ⊗[R K] A K

private def markedProjVariable (i : Fin 3) : markedCoordinateRing K :=
  gradedProjScalarMap (S := S K) (ProjectiveSmoothing.grading K)
    (ProjectiveSmoothing.variableClass K i)

private theorem markedProjVariable_degree (i : Fin 3) :
    markedProjVariable K i ∈ changedGrading K 1 :=
  (gradedProjScalarMap (S := S K) (ProjectiveSmoothing.grading K)).map_mem
    (ProjectiveSmoothing.variableClass_degree_one K i)

/-- The ordered log-residue coordinate sections on the original marked
projective conic, written in its own degree-one graded algebra. -/
def markedProjLogCoordinate (i : Fin 3) : markedCoordinateRing K :=
  let x := markedProjVariable K 0
  let y := markedProjVariable K 1
  let z := markedProjVariable K 2
  let t := markedParameter K
  ![x + y - (t + 1) • z, x - t • z, x - z] i

theorem markedProjLogCoordinate_degree (i : Fin 3) :
    markedProjLogCoordinate K i ∈ changedGrading K 1 := by
  fin_cases i
  · exact (changedGrading K 1).sub_mem
      ((changedGrading K 1).add_mem (markedProjVariable_degree K 0) (markedProjVariable_degree K 1))
      ((changedGrading K 1).smul_mem _ (markedProjVariable_degree K 2))
  · exact (changedGrading K 1).sub_mem (markedProjVariable_degree K 0)
      ((changedGrading K 1).smul_mem _ (markedProjVariable_degree K 2))
  · exact (changedGrading K 1).sub_mem
      (markedProjVariable_degree K 0) (markedProjVariable_degree K 2)

/-- The logarithmic coordinates generate the same homogeneous ideal as the
three original conic coordinates. -/
theorem markedProjLogCoordinate_span :
    Ideal.span (Set.range (markedProjLogCoordinate K)) =
      Ideal.span (Set.range (markedProjVariable K)) := by
  let B := markedCoordinateRing K
  let I : Ideal B := Ideal.span (Set.range (markedProjLogCoordinate K))
  let J : Ideal B := Ideal.span (Set.range (markedProjVariable K))
  let x := markedProjVariable K 0
  let y := markedProjVariable K 1
  let z := markedProjVariable K 2
  let t := markedParameter K
  have hx : x ∈ J := Ideal.subset_span ⟨0, rfl⟩
  have hy : y ∈ J := Ideal.subset_span ⟨1, rfl⟩
  have hz : z ∈ J := Ideal.subset_span ⟨2, rfl⟩
  have ha : x + y - (t + 1) • z ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have hb : x - t • z ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have hc : x - z ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have hsmul (D : Ideal B) (r : S K) {v : B} (hv : v ∈ D) : r • v ∈ D := by
    rw [Algebra.smul_def]
    exact D.mul_mem_left _ hv
  have hUnit : IsUnit (algebraMap (S K) B (1 - t)) := by
    have h : IsUnit (1 - t) := by
      have ht : IsUnit (t - (1 : S K)) := markedParameter_sub_one_unit K
      simpa only [neg_sub] using ht.neg
    exact h.map (algebraMap (S K) B)
  have hzI : z ∈ I := by
    apply (Ideal.unit_mul_mem_iff_mem I hUnit).mp
    rw [← Algebra.smul_def]
    have h := I.sub_mem hb hc
    rw [sub_smul, one_smul]
    convert h using 1
    abel
  have hxI : x ∈ I := by simpa only [sub_add_cancel] using I.add_mem hc hzI
  have hyI : y ∈ I := by
    have h := I.sub_mem (I.add_mem ha (hsmul I (t + 1) hzI)) hxI
    simpa only [sub_add_cancel, add_sub_cancel_left] using h
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact J.sub_mem (J.add_mem hx hy) (hsmul J (t + 1) hz)
    · exact J.sub_mem hx (hsmul J t hz)
    · exact J.sub_mem hx hz
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hxI
    · exact hyI
    · exact hzI

private theorem changedGrade_one_pow_le (d : ℕ) :
    (changedGrading K 1) ^ d ≤ changedGrading K d := by
  induction d with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact SetLike.one_mem_graded _
  | succ d ih =>
    rw [pow_succ, Submodule.mul_le]
    intro f hf g hg
    exact SetLike.mul_mem_graded (ih hf) hg

private def relativeLogPolynomialMap :
    MvPolynomial (Fin 3) (S K) →ₐ[S K] markedCoordinateRing K :=
  MvPolynomial.aeval (markedProjLogCoordinate K)

private theorem relativeLogPolynomialMap_homogeneous (d : ℕ)
    {p : MvPolynomial (Fin 3) (S K)} (hp : p.IsHomogeneous d) :
    relativeLogPolynomialMap K p ∈ changedGrading K d := by
  let f := relativeLogPolynomialMap K
  have h₁ : (MvPolynomial.homogeneousSubmodule (Fin 3) (S K) 1).map f.toLinearMap ≤
      changedGrading K 1 := by
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨p, ⟨i, rfl⟩, rfl⟩
    change MvPolynomial.aeval (markedProjLogCoordinate K) (MvPolynomial.X i) ∈ changedGrading K 1
    rw [MvPolynomial.aeval_X]
    exact markedProjLogCoordinate_degree K i
  have hm : f p ∈ (MvPolynomial.homogeneousSubmodule (Fin 3) (S K) d).map f.toLinearMap :=
    ⟨p, hp, rfl⟩
  rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow] at hm
  exact changedGrade_one_pow_le K d ((pow_le_pow_left' h₁ d) hm)

private abbrev absolutePlaneGrading := MvPolynomial.homogeneousSubmodule (Fin 3) K

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual homogeneous coordinate substitution from the fixed
projective plane into the original marked-conic graded model. -/
def markedProjLogGradedMap : absolutePlaneGrading K →+*ᵍ changedGrading K where
  __ := (relativeLogPolynomialMap K).toRingHom.comp (MvPolynomial.map (algebraMap K (S K)))
  map_mem := fun hp => relativeLogPolynomialMap_homogeneous K _ (hp.map _)

@[simp] theorem markedProjLogGradedMap_X (i : Fin 3) :
    markedProjLogGradedMap K (MvPolynomial.X i) = markedProjLogCoordinate K i := by
  change MvPolynomial.aeval (markedProjLogCoordinate K)
    (MvPolynomial.map (algebraMap K (S K)) (MvPolynomial.X i)) = _
  rw [MvPolynomial.map_X, MvPolynomial.aeval_X]

private theorem changedIrrelevant_le_markedProjVariables :
    (HomogeneousIdeal.irrelevant (changedGrading K)).toIdeal ≤
      Ideal.span (Set.range (markedProjVariable K)) := by
  let J : Ideal (markedCoordinateRing K) := Ideal.span (Set.range (markedProjVariable K))
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd a ha
  change a ∈ ((ProjectiveSmoothing.grading K) d).baseChange (S K) at ha
  rw [Submodule.baseChange_eq_span] at ha
  change a ∈ J
  induction ha using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    have hmem := ProjectiveSmoothing.irrelevant_le_variables K
      (HomogeneousIdeal.mem_irrelevant_of_mem (ProjectiveSmoothing.grading K) hd hx)
    have hmap := Ideal.mem_map_of_mem
      (gradedProjScalarMap (S := S K) (ProjectiveSmoothing.grading K)) hmem
    rw [Ideal.map_span, ← Set.range_comp] at hmap
    exact hmap
  | zero => exact J.zero_mem
  | add a b _ _ ha hb => exact J.add_mem ha hb
  | smul s a _ ha =>
    rw [Algebra.smul_def]
    exact J.mul_mem_left _ ha

private theorem markedProjLogGradedMap_relevant :
    HomogeneousIdeal.irrelevant (changedGrading K) ≤
      (HomogeneousIdeal.irrelevant (absolutePlaneGrading K)).map (markedProjLogGradedMap K) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map]
  apply (changedIrrelevant_le_markedProjVariables K).trans
  rw [← markedProjLogCoordinate_span K, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [← markedProjLogGradedMap_X K i]
  exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem
    (absolutePlaneGrading K) Nat.zero_lt_one (MvPolynomial.isHomogeneous_X K i))

/-- The morphism to the fixed projective plane given by the original
three logarithmic coordinates of a marked conic. -/
def actualMarkedLogarithmicPlaneMap :
    ProjectiveMarkedSmoothing.Family K ⟶ Proj (absolutePlaneGrading K) :=
  (actualMarkedLogarithmicProjIso K).hom ≫
    Proj.map (markedProjLogGradedMap K) (markedProjLogGradedMap_relevant K)

end WP.Geometry.GlobalConormal

import Papers.WP.Proof.AlgebraicGeometry.ActualAugmentationPoleProjChange
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalLineFlat

/-! Transporting a marked Cartesian comparison to the actual ring of a
chosen affine open, including its literal ideal and its marking map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkedDualProjChange

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {I : Ideal A} {J : Ideal B} {K : Ideal C} {φ : A →+* B} {ψ : B →+* C}

/-- Pasting two Cartesian projections preserves the original quotient mark. -/
def comp (P : ActualMarkedDualProjChange I J φ) (Q : ActualMarkedDualProjChange J K ψ)
    (eJ : IdealDualCoefficientCokernel J ≃ₗ[B ⧸ J] B ⧸ J) :
    ActualMarkedDualProjChange I K (ψ.comp φ) where
  hom := Q.hom ≫ P.hom
  ideal := fun _ hx => Q.ideal (P.ideal hx)
  square := by
    have h := Q.square.paste_horiz P.square
    rw [← Spec.map_comp] at h
    exact h
  marked e e' := by
    let h : I ≤ K.comap (ψ.comp φ) := fun _ hx => Q.ideal (P.ideal hx)
    have he : Ideal.quotientMap K (ψ.comp φ) h =
        (Ideal.quotientMap K ψ Q.ideal).comp (Ideal.quotientMap J φ P.ideal) := by
      ext x
      rfl
    rw [← Category.assoc, Q.marked eJ e', Category.assoc, P.marked e eJ, ← Category.assoc,
      ← Spec.map_comp, he]
    rfl

/-- Flat coefficient restriction with its actual extended ideal gives a
Cartesian marked comparison. -/
theorem of_flat (I : Ideal A) [Module.FinitePresentation A I]
    (φ : A →+* B) (hφ : φ.Flat) :
    Nonempty (ActualMarkedDualProjChange I (I.map φ) φ) := by
  let _ := φ.toAlgebra
  let _ : Module.Flat A B := hφ
  let E := flatIdealDualBaseChange (S := B) I
  let f : Module.Dual A I →ₛₗ[algebraMap A B] Module.Dual B (I.map (algebraMap A B)) := {
    toFun := fun η => E ((1 : B) ⊗ₜ[A] η)
    map_add' := by intro x y; rw [tmul_add, map_add]
    map_smul' := by
      intro a x
      rw [← smul_tmul a, Algebra.smul_def, mul_one,
        ← map_smul, smul_tmul', smul_eq_mul, mul_one] }
  have hc (r : A) : f (idealDualCoefficientInclusion I r) =
      idealDualCoefficientInclusion (I.map (algebraMap A B)) (algebraMap A B r) := by
    change E ((1 : B) ⊗ₜ[A] idealDualCoefficientInclusion I r) = _
    unfold E
    rw [flatIdealDualBaseChange_coefficientInclusion, one_mul]
  have hs : Submodule.span B (Set.range f) = ⊤ := by
    let W := Submodule.span B (Set.range f)
    apply top_unique
    intro η hη
    clear hη
    obtain ⟨z,rfl⟩ := E.surjective η
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      have h : b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul]
      exact W.smul_mem b (Submodule.subset_span ⟨x,rfl⟩)
    | add a b ha hb => rw [map_add]; exact W.add_mem ha hb
  have hI : I ≤ (I.map (algebraMap A B)).comap (algebraMap A B) :=
    fun _ hx => Ideal.mem_map_of_mem _ hx
  exact ⟨intrinsicSymmetricProjRestriction _ f hs, hI,
    intrinsicSymmetricProjRestriction_isPullback f hs E (fun _ => rfl),
    idealDualCanonicalMark_naturality _ _ _ hI f hc hs⟩

/-- Faithful coefficients on the chosen coordinate ring imply faithful
coefficients on the isomorphic tensor product. -/
theorem faithful_of_equiv (I : Ideal A) (J : Ideal B) (e : A ≃+* B)
    (he : I.map e.toRingHom = J) (hi : Function.Injective (idealDualCoefficientInclusion J)) :
    Function.Injective (idealDualCoefficientInclusion I) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply e.injective
  apply hi
  ext z
  have hz : z.val ∈ I.map e.toRingHom := he.symm ▸ z.property
  obtain ⟨x,hx,hxz⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hz
  have h : a * x = 0 := DFunLike.congr_fun ha (⟨x,hx⟩ : I)
  change e a * z.val = e 0 * z.val
  rw [map_zero, zero_mul, ← hxz]
  exact (map_mul e a x).symm.trans ((congrArg e h).trans (map_zero e))

/-- Read the marking line back through the actual coordinate ring isomorphism. -/
def line_of_equiv (I : Ideal A) (J : Ideal B) [IsNoetherianRing B] (e : A ≃+* B)
    (he : I.map e.toRingHom = J)
    (eJ : IdealDualCoefficientCokernel J ≃ₗ[B ⧸ J] B ⧸ J) :
    IdealDualCoefficientCokernel I ≃ₗ[A ⧸ I] A ⧸ I := by
  let _ := e.symm.toRingHom.toAlgebra
  let _ : Module.Flat B A := RingHom.Flat.of_bijective e.symm.bijective
  let _ : Module.FinitePresentation B J := Module.finitePresentation_of_finite _ _
  have h : J.map (algebraMap B A) = I := by
    change J.map e.symm.toRingHom = _
    rw [← he, Ideal.map_map]
    rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id A from
      RingHom.ext fun _ => e.symm_apply_apply _, Ideal.map_id]
  rw [← h]
  exact idealDualCanonicalLineFlat J A eJ

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkedDualProjChange

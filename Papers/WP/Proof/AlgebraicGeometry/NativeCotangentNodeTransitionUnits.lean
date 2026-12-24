import Papers.WP.Proof.AlgebraicGeometry.NativeCotangentDeterminantTransition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Both components of an actual transition between minimal nodal
cotangent presentations are units at the node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra Algebra.Extension Matrix IsLocalRing

namespace WP.AlgebraicGeometry

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P Q T : Algebra.Extension R S}

private theorem frame_expand {M : Type*} [AddCommGroup M] [Module S M]
    (e : S ≃ₗ[S] M) (z : M) : z = e.symm z • e 1 := by
  rw [← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]

private theorem relation_scalar_comp
    (e : S ≃ₗ[S] P.Cotangent) (d : S ≃ₗ[S] Q.Cotangent) (c : S ≃ₗ[S] T.Cotangent)
    (f : P.Hom Q) (g : Q.Hom T) :
    nativeCotangentRelationScalar e c (g.comp f) =
      nativeCotangentRelationScalar e d f * nativeCotangentRelationScalar d c g := by
  change c.symm ((Cotangent.map (g.comp f)) (e 1)) = _
  rw [Cotangent.map_comp, LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  have he := frame_expand d (Cotangent.map f (e 1))
  change Cotangent.map f (e 1) = nativeCotangentRelationScalar e d f • d 1 at he
  rw [he, map_smul, map_smul]
  rfl

/-- At the minimal node, actual maps between the presentations agree
on the conormal scalar after taking the residue field. -/
theorem nativeCotangentRelationScalar_residue_eq [IsLocalRing S]
    (e : S ≃ₗ[S] P.Cotangent) (d : S ≃ₗ[S] Q.Cotangent)
    (B : Module.Basis (Fin 2) S P.CotangentSpace)
    (hB : ∀ i, residue S (B.repr (P.cotangentComplex (e 1)) i) = 0)
    (f g : P.Hom Q) :
    residue S (nativeCotangentRelationScalar e d f) = residue S (nativeCotangentRelationScalar e d g) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hs := DFunLike.congr_fun (Cotangent.map_sub_map f g) (e 1)
  change Cotangent.map f (e 1) - Cotangent.map g (e 1) =
    (f.sub g) (P.cotangentComplex (e 1)) at hs
  have h := congrArg d.symm hs
  simp only [map_sub] at h
  change nativeCotangentRelationScalar e d f - nativeCotangentRelationScalar e d g = _ at h
  rw [h]
  let L := d.symm.toLinearMap ∘ₗ (f.sub g)
  let v := P.cotangentComplex (e 1)
  change residue S (L v) = 0
  calc
    _ = residue S (L (∑ i, B.repr v i • B i)) := congrArg (fun z => residue S (L z)) (B.sum_repr v).symm
    _ = ∑ i, residue S (L (B.repr v i • B i)) := by simp only [map_sum]
    _ = 0 := Finset.sum_eq_zero fun i _ => by
      rw [map_smul, smul_eq_mul, map_mul, hB i, zero_mul]

/-- A genuine reverse map of presentations makes the actual conormal
transition invertible at the minimal original node. -/
theorem nativeCotangentRelationScalar_isUnit_at_node [IsLocalRing S]
    (e : S ≃ₗ[S] P.Cotangent) (d : S ≃ₗ[S] Q.Cotangent)
    (B : Module.Basis (Fin 2) S P.CotangentSpace)
    (hB : ∀ i, residue S (B.repr (P.cotangentComplex (e 1)) i) = 0)
    (f : P.Hom Q) (g : Q.Hom P) : IsUnit (nativeCotangentRelationScalar e d f) := by
  have h := nativeCotangentRelationScalar_residue_eq e e B hB (g.comp f) (Hom.id P)
  rw [relation_scalar_comp e d e, map_mul] at h
  have hi : nativeCotangentRelationScalar e e (Hom.id P) = 1 := by
    simp [nativeCotangentRelationScalar]
  rw [hi, map_one] at h
  refine (residue_ne_zero_iff_isUnit _).mp fun hz => ?_
  rw [hz, zero_mul] at h
  exact zero_ne_one h

/-- When the target differential vanishes at the node, actual ambient
cotangent maps of presentations agree in the residue field. -/
theorem nativeCotangentSpace_matrix_residue_eq [IsLocalRing S]
    (d : S ≃ₗ[S] Q.Cotangent)
    (B : Module.Basis (Fin 2) S P.CotangentSpace) (D : Module.Basis (Fin 2) S Q.CotangentSpace)
    (hD : ∀ i, residue S (D.repr (Q.cotangentComplex (d 1)) i) = 0)
    (f g : P.Hom Q) :
    (residue S).mapMatrix (LinearMap.toMatrix B D (CotangentSpace.map f)) =
      (residue S).mapMatrix (LinearMap.toMatrix B D (CotangentSpace.map g)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hs := DFunLike.congr_fun (CotangentSpace.map_sub_map f g) (B j)
  change (CotangentSpace.map f) (B j) - (CotangentSpace.map g) (B j) =
    Q.cotangentComplex ((f.sub g) (B j)) at hs
  have h := congrArg (fun z => D.repr z i) hs
  simp only [map_sub, Finsupp.sub_apply] at h
  rw [h, frame_expand d ((f.sub g) (B j)), map_smul, map_smul]
  simp [smul_eq_mul, hD]

/-- With a genuine reverse map of presentations, the actual ambient
Jacobian matrix is invertible at the minimal original node. -/
theorem nativeCotangentSpace_matrix_isUnit_at_node [IsLocalRing S]
    (e : S ≃ₗ[S] P.Cotangent)
    (B : Module.Basis (Fin 2) S P.CotangentSpace) (D : Module.Basis (Fin 2) S Q.CotangentSpace)
    (hB : ∀ i, residue S (B.repr (P.cotangentComplex (e 1)) i) = 0)
    (f : P.Hom Q) (g : Q.Hom P) : IsUnit (LinearMap.toMatrix B D (CotangentSpace.map f)) := by
  have h := nativeCotangentSpace_matrix_residue_eq e B B hB (g.comp f) (Hom.id P)
  rw [CotangentSpace.map_comp, LinearMap.restrictScalars_self, LinearMap.toMatrix_comp B D B,
    CotangentSpace.map_id, LinearMap.toMatrix_id, map_one] at h
  have hdet := congrArg Matrix.det h
  rw [← RingHom.map_det, Matrix.det_mul, map_mul, Matrix.det_one] at hdet
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  refine (residue_ne_zero_iff_isUnit _).mp fun hz => ?_
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet

end WP.AlgebraicGeometry

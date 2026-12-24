import Papers.WP.Proof.AlgebraicGeometry.TwoTermCotangentDeterminantHomotopy
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Extension.Cotangent.Basic

/-! Transition of the determinant of rank-one and rank-two native
cotangent spaces along actual maps of algebra presentations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra Algebra.Extension Matrix

namespace WP.AlgebraicGeometry

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {P Q : Algebra.Extension R S}

private theorem scalarFrame_expand {M : Type*} [AddCommGroup M] [Module S M]
    (e : S ≃ₗ[S] M) (z : M) : z = e.symm z • e 1 := by
  rw [← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]

/-- The coordinate of the genuine conormal map in the two frames. -/
def nativeCotangentRelationScalar (e : S ≃ₗ[S] P.Cotangent) (e' : S ≃ₗ[S] Q.Cotangent)
    (f : P.Hom Q) : S :=
  e'.symm (Cotangent.map f (e 1))

/-- Both actual maps of polynomial presentations have the same determinant
transition when their conormal factors are units. Their difference on
both degrees is supplied by `Extension.Hom.sub`. -/
theorem nativeCotangentDeterminantTransition_eq
    (e : S ≃ₗ[S] P.Cotangent) (e' : S ≃ₗ[S] Q.Cotangent)
    (B : Module.Basis (Fin 2) S P.CotangentSpace) (B' : Module.Basis (Fin 2) S Q.CotangentSpace)
    (f g : P.Hom Q) (a b : Sˣ)
    (ha : (a : S) = nativeCotangentRelationScalar e e' f)
    (hb : (b : S) = nativeCotangentRelationScalar e e' g) :
    (LinearMap.toMatrix B B' (CotangentSpace.map f)).det * (↑a⁻¹ : S) =
      (LinearMap.toMatrix B B' (CotangentSpace.map g)).det * (↑b⁻¹ : S) := by
  let M := LinearMap.toMatrix B B' (CotangentSpace.map f)
  let N := LinearMap.toMatrix B B' (CotangentSpace.map g)
  let v : Fin 2 → S := B.repr (P.cotangentComplex (e 1))
  let w : Fin 2 → S := B'.repr (Q.cotangentComplex (e' 1))
  let h : Fin 2 → S := fun j => e'.symm ((f.sub g) (B j))
  have hN : N.mulVec v = (b : S) • w := by
    rw [show N.mulVec v = B'.repr (CotangentSpace.map g (P.cotangentComplex (e 1))) from
      (CotangentSpace.map g).toMatrix_mulVec_repr B B' (P.cotangentComplex (e 1))]
    rw [CotangentSpace.map_cotangentComplex]
    have hg := scalarFrame_expand e' (Cotangent.map g (e 1))
    change Cotangent.map g (e 1) = nativeCotangentRelationScalar e e' g • e' 1 at hg
    rw [hg, ← hb, map_smul, map_smul]
    rfl
  have hM : M - N = Matrix.vecMulVec w h := by
    ext i j
    have hs := DFunLike.congr_fun (CotangentSpace.map_sub_map f g) (B j)
    change (CotangentSpace.map f) (B j) - (CotangentSpace.map g) (B j) =
      Q.cotangentComplex ((f.sub g) (B j)) at hs
    have he := congrArg (fun z => B'.repr z i) hs
    have hh := scalarFrame_expand e' ((f.sub g) (B j))
    change (f.sub g) (B j) = h j • e' 1 at hh
    rw [hh, map_smul] at he
    simpa [M, N, w, LinearMap.toMatrix_apply, Matrix.vecMulVec_apply, mul_comm] using he
  have hab : (a : S) = (b : S) + h ⬝ᵥ v := by
    have hs := DFunLike.congr_fun (Cotangent.map_sub_map f g) (e 1)
    change Cotangent.map f (e 1) - Cotangent.map g (e 1) =
      (f.sub g) (P.cotangentComplex (e 1)) at hs
    let l := e'.symm.toLinearMap ∘ₗ (f.sub g)
    have he := congrArg (fun z => e'.symm z) hs
    simp only [map_sub] at he
    change nativeCotangentRelationScalar e e' f - nativeCotangentRelationScalar e e' g =
      l (P.cotangentComplex (e 1)) at he
    rw [← ha, ← hb] at he
    have hsum : l (P.cotangentComplex (e 1)) = h ⬝ᵥ v := by
      conv_lhs => rw [← B.sum_repr (P.cotangentComplex (e 1))]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      change v j * h j = h j * v j
      exact mul_comm _ _
    rw [hsum] at he
    exact sub_eq_iff_eq_add'.mp he
  change M.det * (↑a⁻¹ : S) = N.det * (↑b⁻¹ : S)
  rw [sub_eq_iff_eq_add.mp hM, add_comm (Matrix.vecMulVec w h)]
  exact cotangentDeterminant_frameHomotopy N v w h a b hN hab

end WP.AlgebraicGeometry

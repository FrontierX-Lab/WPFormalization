import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalCorrection

/-! Changing the evaluation frames of a split divisor by arbitrary units.
This fixes its equation, exactness and all nonvanishing conditions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

section Graded

variable {A : Type} [CommRing A] [Algebra R A]
    (P : ℕ → Submodule R A) [GradedAlgebra P] (v : A →ₐ[R] R) (c : R)

def scaleEval : A →ₐ[R] R :=
  (DirectSum.toAlgebra R (fun i => ↥(P i))
    (fun i => c ^ i • v.toLinearMap.comp (P i).subtype) (by
      change c ^ 0 * v 1 = 1
      rw [pow_zero, one_mul, map_one]) (by
      intro i j a b
      change c ^ (i + j) * v (a.val * b.val) = c ^ i * v a.val * (c ^ j * v b.val)
      rw [pow_add, map_mul]
      ac_rfl)).comp (DirectSum.decomposeAlgEquiv P).toAlgHom

theorem scaleEval_grade {a : A} (h : a ∈ P d) : scaleEval P v c a = c ^ d * v a := by
  rw [scaleEval, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, DirectSum.decomposeAlgEquiv_apply,
    DirectSum.decompose_of_mem P h, DirectSum.toAlgebra_apply, DirectSum.toSemiring_of]
  rfl

end Graded

namespace Cut

variable (C : Cut F a k) (u : Fin k → Rˣ)

def rescale : Cut F a k where
  eqn := C.eqn
  grade := C.grade
  eval i := scaleEval (actualStablePowerPiece F) (C.eval i) (u i : R)
  vanishes i := by
    rw [scaleEval_grade _ _ _ C.grade, C.vanishes, mul_zero]

theorem scaled (i : Fin k) {x : ringOf F} (hx : x ∈ actualStablePowerPiece F d) :
    (C.rescale u).eval i x = (u i : R) ^ d * C.eval i x :=
  scaleEval_grade (actualStablePowerPiece F) (C.eval i) _ hx

theorem good_rescale (h : Good C) : Good (C.rescale u) where
  regular := h.regular
  exact d hd hd' := by
    have he := h.exact d hd hd'
    constructor
    · intro x hx e
      apply he.recover x hx
      funext i
      have hv : (C.rescale u).eval i x = 0 := congrFun e i
      rw [C.scaled u i hx] at hv
      exact ((u i).isUnit.pow (a + d)).mul_right_eq_zero.mp hv
    · intro v
      obtain ⟨x,hx,hv⟩ := he.onto (fun i => ((↑(u i)⁻¹ : R) ^ (a + d)) * v i)
      refine ⟨x,hx,?_⟩
      funext i
      have heq : C.eval i x = (↑(u i)⁻¹ : R) ^ (a + d) * v i := congrFun hv i
      change (C.rescale u).eval i x = _
      rw [C.scaled u i hx, heq, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

theorem rescale_transport : Transport C (C.rescale u) (Iso.refl F) 1 u := by
  constructor
  · rw [forward_id, Units.val_one, one_smul]
    rfl
  · intro i d x hx
    rw [forward_id, RingHom.id_apply]
    exact C.scaled u i hx

theorem along_rescale (D : Cut F b l) :
    along D (C.rescale u) = (∏ i, (u i : R)) ^ b * along D C := by
  simp only [along, C.scaled u _ D.grade, Finset.prod_mul_distrib, Finset.prod_pow]

theorem apart_rescale {D : Cut F b l} (h : Apart C D) : Apart (C.rescale u) D where
  left := h.left
  right := by
    rw [C.along_rescale u, ← Units.coe_prod]
    exact ((Units.isUnit _).pow _).mul h.right

end Cut

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

import Mathlib.Algebra.Ring.Equiv

/-! Returning the legs of a commutative square through their original ring isomorphisms. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry

/-- Two commutative squares remain commutative after returning through the indicated
isomorphic legs. This separates actual ring-map algebra from dependent geometric types. -/
theorem actualRingHomConjugateSquare {A B C D U V : Type}
    [Semiring A] [Semiring B] [Semiring C] [Semiring D] [Semiring U] [Semiring V]
    (f : A →+* B) (g : C →+* D) (p : A →+* U) (q : B →+* V)
    (l : C ≃+* U) (r : D ≃+* V) (h : U →+* V)
    (h₀ : q.comp f = h.comp p)
    (h₁ : r.toRingHom.comp g = h.comp l.toRingHom) :
    (r.symm.toRingHom.comp q).comp f = g.comp (l.symm.toRingHom.comp p) := by
  ext x
  change r.symm (q (f x)) = g (l.symm (p x))
  apply r.injective
  rw [RingEquiv.apply_symm_apply]
  have h₀' := DFunLike.congr_fun h₀ x
  have h₁' := DFunLike.congr_fun h₁ (l.symm (p x))
  rw [RingHom.comp_apply, RingHom.comp_apply] at h₀' h₁'
  change r (g (l.symm (p x))) = h (l (l.symm (p x))) at h₁'
  rw [RingEquiv.apply_symm_apply] at h₁'
  exact h₀'.trans h₁'.symm

end WP.AlgebraicGeometry

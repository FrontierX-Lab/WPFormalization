import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! Integral closures transport along actual isomorphisms of a commutative
base/ambient ring square. This is used for the canonical ΓSpec isomorphisms. -/
noncomputable section
namespace WP.Geometry.IntegralClosureTransport

variable {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra S B]
variable (a : R ≃+* S) (b : A ≃+* B)
variable (h : (algebraMap S B).comp a.toRingHom = b.toRingHom.comp (algebraMap R A))

include h in
theorem inverse_square :
    (algebraMap R A).comp a.symm.toRingHom = b.symm.toRingHom.comp (algebraMap S B) := by
  apply RingHom.ext
  intro s
  apply b.injective
  have hs := congrArg (fun f : R →+* B => f (a.symm s)) h
  change algebraMap S B (a (a.symm s)) = b (algebraMap R A (a.symm s)) at hs
  change b (algebraMap R A (a.symm s)) = b (b.symm (algebraMap S B s))
  rw [b.apply_symm_apply]
  rw [a.apply_symm_apply] at hs
  exact hs.symm

def equiv : integralClosure R A ≃+* integralClosure S B where
  toFun x := ⟨b x.val, x.property.map_of_comp_eq a.toRingHom b.toRingHom h⟩
  invFun y := ⟨b.symm y.val, y.property.map_of_comp_eq a.symm.toRingHom b.symm.toRingHom
    (inverse_square a b h)⟩
  left_inv x := Subtype.ext (b.symm_apply_apply x.val)
  right_inv y := Subtype.ext (b.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (b.map_mul x.val y.val)
  map_add' x y := Subtype.ext (b.map_add x.val y.val)

@[simp] theorem equiv_coe (x : integralClosure R A) : (equiv a b h x).val = b x.val := rfl

@[simp] theorem equiv_symm_coe (y : integralClosure S B) :
    ((equiv a b h).symm y).val = b.symm y.val := rfl

theorem equiv_algebraMap (r : R) :
    equiv a b h (algebraMap R (integralClosure R A) r) =
      algebraMap S (integralClosure S B) (a r) := by
  apply Subtype.ext
  exact (congrArg (fun f : R →+* B => f r) h).symm

end WP.Geometry.IntegralClosureTransport

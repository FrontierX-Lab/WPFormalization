import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Equiv

/-! Compatibility of actual affine section comparisons with changing both
base rings in a commutative diagram. -/

set_option autoImplicit false

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {A B C D X Y Z W : Type*}
  [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [CommRing X] [CommRing Y] [CommRing Z] [CommRing W]

/-- Transporting the original and restricted comparisons through their
original coefficient readouts preserves the commuting square. -/
theorem affineSectionComparisonTransport_commutes
    (a : A ≃+* X) (b : B ≃+* Y) (c : C ≃+* Z) (d : D ≃+* W)
    (m : X →+* Y) (n : Z →+* W) (u : X →+* Z) (v : Y →+* W)
    (i : A →+* C) (j : B →+* D)
    (hu : u.comp a.toRingHom = c.toRingHom.comp i)
    (hv : v.comp b.toRingHom = d.toRingHom.comp j)
    (hm : v.comp m = n.comp u) :
    (d.symm.toRingHom.comp (n.comp c.toRingHom)).comp i =
      j.comp (b.symm.toRingHom.comp (m.comp a.toRingHom)) := by
  apply RingHom.ext
  intro x
  have hu' : u (a x) = c (i x) := DFunLike.congr_fun hu x
  have hm' : v (m (a x)) = n (u (a x)) := DFunLike.congr_fun hm (a x)
  have hv' : v (b (b.symm (m (a x)))) = d (j (b.symm (m (a x)))) :=
    DFunLike.congr_fun hv (b.symm (m (a x)))
  apply d.injective
  change d (d.symm (n (c (i x)))) = d (j (b.symm (m (a x))))
  rw [RingEquiv.apply_symm_apply, ← hu', ← hm', ← hv', RingEquiv.apply_symm_apply]

end WP.AlgebraicGeometry.AffineDescent.AffineCech

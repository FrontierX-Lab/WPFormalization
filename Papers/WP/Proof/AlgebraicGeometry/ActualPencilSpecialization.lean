import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFreeAlgebra

/-! Algebra maps induced by specialization of the coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

variable [Fintype ι] [DecidableEq ι] {c : Table d R} {o : ι}
    (h : Good o c) (f : MvPolynomial Bool R →+* S)

namespace Carrier


variable {R' : Type} [CommRing R'] {c' : Table d R'} (h' : Good o c')
    (f' : MvPolynomial Bool R' →+* S)

theorem coord_mul (x y : Carrier h f) :
    coordinates h f (x * y) = mult f c (coordinates h f x) (coordinates h f y) := rfl

theorem coord_one : coordinates h f 1 = fun j => if j = o then 1 else 0 := rfl

theorem coord_scalar (r : S) :
    coordinates h f (algebraMap S (Carrier h f) r) =
      fun j => if j = o then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, coord_one]
  funext j
  simp [mul_ite]

def specialize (e : ∀ i j k, f (entry c i j k) = f' (entry c' i j k)) :
    Carrier h f ≃ₐ[S] Carrier h' f' :=
  AlgEquiv.ofLinearEquiv ((coordinates h f).trans (coordinates h' f').symm) rfl
    (fun x y => by
      apply (coordinates h' f').injective
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, coord_mul]
      funext k
      simp only [mult, e])

variable {S' : Type} [CommRing S'] (u : S →+* S')

def changeScalars : Carrier h f →+* Carrier h (u.comp f) where
  toFun x := (coordinates h (u.comp f)).symm (u ∘ coordinates h f x)
  map_one' := by
    apply (coordinates h (u.comp f)).injective
    simp only [LinearEquiv.apply_symm_apply, coord_one]
    funext j
    split <;> simp_all
  map_zero' := by
    apply (coordinates h (u.comp f)).injective
    simp
  map_add' x y := by
    apply (coordinates h (u.comp f)).injective
    simp only [map_add, LinearEquiv.apply_symm_apply]
    funext j
    simp
  map_mul' x y := by
    apply (coordinates h (u.comp f)).injective
    simp only [LinearEquiv.apply_symm_apply, coord_mul]
    funext k
    simp only [Function.comp_apply, mult, map_sum, map_mul, RingHom.comp_apply]

theorem coord_changeScalars (x : Carrier h f) :
    coordinates h (u.comp f) (changeScalars h f u x) = u ∘ coordinates h f x :=
  (coordinates h (u.comp f)).apply_symm_apply _

end Carrier

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

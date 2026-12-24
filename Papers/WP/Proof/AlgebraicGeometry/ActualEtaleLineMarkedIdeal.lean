import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleMarkedSectionIdeal
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Localization

/-! In an actual étale coordinate over a relative line, the original
section is a regular principal ideal in a neighbourhood of the mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Algebra

namespace WP.AlgebraicGeometry

set_option maxHeartbeats 900000 in
-- The actual local chart expressions retain their full scheme and module data.
/-- A genuine section on an étale affine line chart is defined, after shrinking
around the complete affine section, by the regular coordinate minus its actual value. -/
theorem actualEtaleLineMarkedIdeal_regularPrincipal_over_any_base
    {B A : Type} [CommRing B] [CommRing A] [Algebra B A]
    (q : A →ₐ[B] B) (j : Polynomial B →ₐ[B] A) (hj : j.toRingHom.Etale) :
    ∃ d : A, q d = 1 ∧ let T := Localization.Away d
      ∃ q' : T →ₐ[B] B, (∀ x, q' (algebraMap A T x) = q x) ∧
        let y := algebraMap A T (j (Polynomial.X - Polynomial.C (q (j Polynomial.X))))
        RingHom.ker q'.toRingHom = Ideal.span {y} ∧ y ∈ nonZeroDivisorsRight T := by
  let x := q (j Polynomial.X)
  let p : Polynomial B →ₐ[B] B := Polynomial.aeval x
  let aA := j.toRingHom.toAlgebra
  let : Algebra (Polynomial B) A := aA
  let : SMul (Polynomial B) A := aA.toSMul
  let : Module (Polynomial B) A := aA.toModule
  let : Algebra.Etale (Polynomial B) A := hj
  have hMark : q.comp j = p := by
    apply Polynomial.algHom_ext
    change x = Polynomial.aeval x Polynomial.X
    rw [Polynomial.aeval_X]
  have hJ : j.toRingHom.FormallyEtale := show FormallyEtale (Polynomial B) A from inferInstance
  let : IsScalarTower B (Polynomial B) A := IsScalarTower.of_algebraMap_eq
    (R := B) (S := Polynomial B) (A := A) (fun a => (j.commutes a).symm)
  let : Algebra.FinitePresentation B A := Algebra.FinitePresentation.trans B (Polynomial B) A
  have hFG : (RingHom.ker q.toRingHom).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective q (fun a => ⟨algebraMap B A a, q.commutes a⟩)
  obtain ⟨d, hd, q', hq', hKer⟩ :=
    relativeEtaleMarkedSectionIdeal_onPrincipalOpen_of_fg p q j hJ hMark hFG
  let T := Localization.Away d
  let r := (algebraMap A T).comp j.toRingHom
  let aT := r.toAlgebra
  let : Algebra (Polynomial B) T := aT
  let : SMul (Polynomial B) T := aT.toSMul
  let : Module (Polynomial B) T := aT.toModule
  let : IsScalarTower (Polynomial B) A T := IsScalarTower.of_algebraMap_eq
    (R := Polynomial B) (S := A) (A := T) fun _ => rfl
  let : Module.Flat A T := IsLocalization.flat T (Submonoid.powers d)
  let : Module.Flat (Polynomial B) T := Module.Flat.trans (Polynomial B) A T
  let a := (Polynomial.X - Polynomial.C x)
  let y := r a
  refine ⟨d, hd, q', hq', ?_, ?_⟩
  · have hp : RingHom.ker p.toRingHom = Ideal.span {a} := by
      ext z
      change Polynomial.eval x z = 0 ↔ z ∈ Ideal.span {Polynomial.X - Polynomial.C x}
      rw [Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    rw [hKer, hp, Ideal.map_span, Set.image_singleton]
    rfl
  · have ha := (Polynomial.monic_X_sub_C x).mem_nonZeroDivisors
    have hh : IsSMulRegular T a := Module.Flat.isSMulRegular_of_nonZeroDivisors ha
    change y ∈ nonZeroDivisorsRight T
    rw [mem_nonZeroDivisorsRight_iff]
    intro t ht
    apply hh
    change y * t = y * 0
    rw [mul_comm y t, ht, mul_zero]


/-- The original Noetherian chart statement, with the same selected section ideal. -/
theorem actualEtaleLineMarkedIdeal_regularPrincipal
    {B A : Type} [CommRing B] [CommRing A] [Algebra B A] [IsNoetherianRing A]
    (q : A →ₐ[B] B) (j : Polynomial B →ₐ[B] A) (hj : j.toRingHom.Etale) :
    ∃ d : A, q d = 1 ∧ let T := Localization.Away d
      ∃ q' : T →ₐ[B] B, (∀ x, q' (algebraMap A T x) = q x) ∧
        let y := algebraMap A T (j (Polynomial.X - Polynomial.C (q (j Polynomial.X))))
        RingHom.ker q'.toRingHom = Ideal.span {y} ∧ y ∈ nonZeroDivisorsRight T :=
  actualEtaleLineMarkedIdeal_regularPrincipal_over_any_base q j hj

end WP.AlgebraicGeometry

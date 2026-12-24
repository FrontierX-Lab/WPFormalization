import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Ring.Regular

/-! An actual regular Cartier generator identifies the iterated
conductor-and-mark Hom with the Hom of the literal product ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry.MarkedCurves

variable (A : Type) [CommRing A] (a : A) (h : IsRegular a) (I : Ideal A)

private abbrev J : Ideal A := Ideal.span {a}
private abbrev generator : J A a := ⟨a, Ideal.subset_span (Set.mem_singleton _)⟩

/-- Multiplication by the actual Cartier generator identifies the
true conductor ideal with its literal product with the mark ideal. -/
def actualCartierMark_timesIdeal :
    I ≃ₗ[A] J A a * I := by
  let f : I →ₗ[A] J A a * I :=
    { toFun := fun x ↦ ⟨a * x,
        Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _)) x.property⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a x y)
      map_smul' := fun r x ↦ Subtype.ext (by
        change a * (r * x.val) = r * (a * x.val)
        rw [mul_left_comm]) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y hx
    exact Subtype.ext (h.left (congrArg Subtype.val hx))
  · intro x
    obtain ⟨y, hy, he⟩ := Ideal.mem_span_singleton_mul.mp x.property
    exact ⟨⟨y, hy⟩, Subtype.ext he⟩

/-- The exact coefficient on the literal ideal product is genuine
multiplication by the original Cartier generator. -/
theorem actualCartierMark_timesIdeal_apply (x : I) :
    (actualCartierMark_timesIdeal A a h I x : A) = a * x := rfl

private def markGeneratorFrame : A ≃ₗ[A] J A a := by
  let f : A →ₗ[A] J A a :=
    { toFun := fun x ↦ ⟨a * x, Ideal.mem_span_singleton.mpr ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add a x y)
      map_smul' := fun r x ↦ Subtype.ext (by
        change a * (r * x) = r * (a * x)
        rw [mul_left_comm]) }
  exact LinearEquiv.ofBijective f ⟨fun _ _ he ↦ h.left (congrArg Subtype.val he),
    fun ⟨_, hx⟩ ↦ by
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hx
      exact ⟨x, rfl⟩⟩

private theorem markGeneratorFrame_one : markGeneratorFrame A a h 1 = generator A a :=
  Subtype.ext (mul_one a)

/-- A regular principal ideal is framed by its literal generating element. -/
def actualRegularPrincipalIdealFrame : A ≃ₗ[A] J A a :=
  markGeneratorFrame A a h

/-- The genuine frame at one is exactly the original principal generator. -/
theorem actualRegularPrincipalIdealFrame_one :
    actualRegularPrincipalIdealFrame A a h 1 = generator A a :=
  markGeneratorFrame_one A a h

variable (M : Type) [AddCommGroup M] [Module A M]

/-- A true Cartier marking twist of the actual conductor Hom on an
affine chart is the direct twist by the genuine product ideal. -/
def actualCartierMark_conductorHomProduct :
    (J A a →ₗ[A] (I →ₗ[A] M)) ≃ₗ[A] (J A a * I →ₗ[A] M) :=
  LinearEquiv.congrLeft (I →ₗ[A] M) A (markGeneratorFrame A a h).symm ≪≫ₗ
    LinearMap.ringLmapEquivSelf A A (I →ₗ[A] M) ≪≫ₗ
    LinearEquiv.congrLeft M A (actualCartierMark_timesIdeal A a h I)

set_option maxHeartbeats 750000 in
-- Read evaluation on the same original product coefficients and Cartier generator.
/-- On an actual product element a*x, the genuine direct twist
evaluates exactly by the original marking and conductor evaluations. -/
theorem actualCartierMark_conductorHomProduct_apply
    (f : J A a →ₗ[A] (I →ₗ[A] M)) (x : I) :
    actualCartierMark_conductorHomProduct A a h I M f (actualCartierMark_timesIdeal A a h I x) =
      f (generator A a) x := by
  change f (markGeneratorFrame A a h 1)
      ((actualCartierMark_timesIdeal A a h I).symm (actualCartierMark_timesIdeal A a h I x)) = _
  rw [markGeneratorFrame_one, LinearEquiv.symm_apply_apply]

end WP.AlgebraicGeometry.MarkedCurves

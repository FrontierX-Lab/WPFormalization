import Papers.WP.Proof.AlgebraicGeometry.ActualStableForgetPointLifts

/-! Relative Yoneda representation of the presheaf of one-marked lifts of an
actual stable unmarked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev S := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver S g n
private abbrev W (g : ℕ) := StableCurveWithSection S g

variable {g : ℕ} (h : 2 < 2 * g)

namespace StableMarkedFamilyOver

open Opposite

variable (Y : M g 0)

private abbrev C := (forgetPointTests Y).FullSubcategory

namespace ForgetPointLift

variable {Y} {t t' : C Y}

/-- The action of a test arrow on isomorphism classes comes from actual
Cartesian pullback. The quotient is by vertical marked isomorphism. -/
def restrictClasses (f : t' ⟶ t) : Classes h Y t → Classes h Y t' :=
  Quotient.map (fun a => restrict a f) (by
    intro a b hab
    apply (related_iff _ _).2
    rw [restrict_point, restrict_point, (related_iff _ _).1 hab])

theorem restrictClasses_evaluate (f : t' ⟶ t) (a : Classes h Y t) :
    evaluate h Y t' (restrictClasses h f a) = f ≫ evaluate h Y t a := by
  induction a using Quotient.inductionOn with
  | _ a => exact restrict_point a f

variable (Y t)

/-- The quotient by vertical marked isomorphisms is small even though the
original lifts range over arbitrary schemes. -/
instance classesSmall : Small.{0} (Classes h Y t) :=
  small_of_injective (evaluate_injective h Y t)

/-- The equivalence used only for resizing the presheaf into the hom universe. -/
abbrev resize : Classes h Y t ≃ Shrink.{0} (Classes h Y t) := equivShrink _

/-- Evaluate the small type of marked classes on the retained point. -/
def smallEvaluation : Shrink.{0} (Classes h Y t) ≃ (t ⟶ forgetPointCurve Y) :=
  (resize h Y t).symm.trans (evaluationEquiv h Y t)

variable {Y t}

/-- Pullback on the resized quotient. -/
def smallRestrict (f : t' ⟶ t) (a : Shrink.{0} (Classes h Y t)) : Shrink.{0} (Classes h Y t') :=
  resize h Y t' (restrictClasses h f ((resize h Y t).symm a))

theorem smallRestrict_evaluate (f : t' ⟶ t) (a : Shrink.{0} (Classes h Y t)) :
    smallEvaluation h Y t' (smallRestrict h f a) = f ≫ smallEvaluation h Y t a := by
  change evaluate h Y t' ((resize h Y t').symm (resize h Y t' _)) =
    f ≫ evaluate h Y t ((resize h Y t).symm a)
  rw [Equiv.symm_apply_apply, restrictClasses_evaluate]

end ForgetPointLift

open ForgetPointLift

/-- On the locally Noetherian slice, send a test to vertical isomorphism
classes of marked lifts, with their ordinary Cartesian pullbacks. -/
def forgetPointLiftPresheaf : (C Y)ᵒᵖ ⥤ Type where
  obj t := Shrink.{0} (Classes h Y t.unop)
  map f := ↾(smallRestrict h f.unop)
  map_id t := by
    apply ConcreteCategory.hom_ext
    intro a
    apply (smallEvaluation h Y t.unop).injective
    change smallEvaluation h Y t.unop (smallRestrict h (𝟙 t.unop) a) = smallEvaluation h Y _ a
    rw [smallRestrict_evaluate, Category.id_comp]
  map_comp {t t' t''} f e := by
    apply ConcreteCategory.hom_ext
    intro a
    apply (smallEvaluation h Y t''.unop).injective
    change smallEvaluation h Y t''.unop (smallRestrict h (e.unop ≫ f.unop) a) =
      smallEvaluation h Y t''.unop (smallRestrict h e.unop (smallRestrict h f.unop a))
    rw [smallRestrict_evaluate, smallRestrict_evaluate, smallRestrict_evaluate, Category.assoc]

/-- The representing object in the slice is the given family itself. Evaluation
is the image of its sole marked point under stabilization. -/
def forgetPointLiftRepresentableBy :
    (forgetPointLiftPresheaf h Y).RepresentableBy (forgetPointCurve Y) where
  homEquiv {t} := (smallEvaluation h Y t).symm
  homEquiv_comp {t t'} f u := by
    change (smallEvaluation h Y t).symm (f ≫ u) =
      smallRestrict h f ((smallEvaluation h Y t').symm u)
    apply (smallEvaluation h Y t).injective
    rw [Equiv.apply_symm_apply, smallRestrict_evaluate, Equiv.apply_symm_apply]

/-- The representing bijection recovers the literal retained test of each lift. -/
theorem forgetPointLiftRepresentableBy_point {t : C Y} (A : ForgetPointLift h Y t) :
    (forgetPointLiftRepresentableBy h Y).homEquiv.symm
      (resize h Y t (Quotient.mk _ A)) = A.point := by
  change evaluate h Y t ((resize h Y t).symm (resize h Y t (Quotient.mk _ A))) = _
  rw [Equiv.symm_apply_apply]
  rfl

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves

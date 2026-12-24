import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierSum
import Papers.WP.Proof.AlgebraicGeometry.IdealSheafComapProduct

/-! The actual Cartier sum of markings commutes with Cartesian base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem comapProductIdeal {X Y : Scheme.{0}} (f : X ⟶ Y) {J : Type}
    (s : Finset J) (I : J → Y.IdealSheafData) :
    (∏ j ∈ s, I j).comap f = ∏ j ∈ s, (I j).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Scheme.IdealSheafData.comap_top _
  | insert j t hj h => simp [Finset.prod_insert hj, idealSheafComap_mul, h]

variable {S T : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n) (f : T ⟶ S)

/-- The actual sum of the marked divisors of the Cartesian family has
the pullback defining ideal on its actual total space. -/
theorem actualStableMarkingDivisorIdeal_baseChange :
    actualStableMarkingDivisorIdeal (cartesianStableFamily F f) =
      (actualStableMarkingDivisorIdeal F).comap (pullback.fst F.prestable.projection f) := by
  unfold actualStableMarkingDivisorIdeal
  rw [comapProductIdeal]
  exact Finset.prod_congr rfl fun k _ => actualStableMarkedIdeal_baseChange F f k

private def subschemeIsoOfComap {X Y : Scheme.{0}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (J : X.IdealSheafData) (h : J = I.comap f) :
    J.subscheme ≅ pullback f I.subschemeι :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme h) ≪≫ I.comapIso f

private theorem subschemeIsoOfComap_fst {X Y : Scheme.{0}} (f : X ⟶ Y) (I : Y.IdealSheafData)
    (J : X.IdealSheafData) (h : J = I.comap f) :
    (subschemeIsoOfComap f I J h).hom ≫ pullback.fst f I.subschemeι = J.subschemeι := by
  subst J
  simp [subschemeIsoOfComap]

/-- The actual marked divisor is the literal Cartesian pullback of the
original closed marking subscheme. -/
def actualStableMarkingDivisor_cartesianIso :
    (actualStableMarkingDivisorIdeal (cartesianStableFamily F f)).subscheme ≅
      pullback (pullback.fst F.prestable.projection f)
        (actualStableMarkingDivisorIdeal F).subschemeι :=
  subschemeIsoOfComap _ _ _ (actualStableMarkingDivisorIdeal_baseChange F f)

/-- The Cartesian divisor identification preserves the actual divisor inclusion. -/
theorem actualStableMarkingDivisor_cartesianIso_fst :
    (actualStableMarkingDivisor_cartesianIso F f).hom ≫ pullback.fst _ _ =
      (actualStableMarkingDivisorIdeal (cartesianStableFamily F f)).subschemeι :=
  subschemeIsoOfComap_fst _ _ _ (actualStableMarkingDivisorIdeal_baseChange F f)

section FamilyIso

variable {B : Scheme.{0}} {g n : ℕ} {H F : StableMarkedCurveFamily B g n}
  (a : MarkedFamilyIso H.prestable.projection F.prestable.projection
    H.prestable.marks F.prestable.marks)

/-- An exact marked-family isomorphism preserves the full original
Cartier marking ideal, including the section labels. -/
theorem actualStableMarkingDivisorIdeal_familyIso :
    actualStableMarkingDivisorIdeal H =
      (actualStableMarkingDivisorIdeal F).comap a.iso.hom := by
  unfold actualStableMarkingDivisorIdeal
  rw [comapProductIdeal]
  refine Finset.prod_congr rfl fun i _ => ?_
  let : IsClosedImmersion (F.prestable.marks i) := stableMarked_section_isClosedImmersion F i
  let e : IsPullback (H.prestable.marks i) (𝟙 B) a.iso.hom (F.prestable.marks i) :=
    IsPullback.of_vert_isIso ⟨by rw [a.marks, Category.id_comp]⟩
  rw [← e.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

/-- The scheme of the actual full marking divisor is preserved by the
given marked-family isomorphism. -/
def actualStableMarkingDivisor_familyIso :
    (actualStableMarkingDivisorIdeal H).subscheme ≅
      pullback a.iso.hom (actualStableMarkingDivisorIdeal F).subschemeι :=
  subschemeIsoOfComap _ _ _ (actualStableMarkingDivisorIdeal_familyIso a)

/-- This divisor identification carries the original closed inclusion. -/
theorem actualStableMarkingDivisor_familyIso_fst :
    (actualStableMarkingDivisor_familyIso a).hom ≫ pullback.fst _ _ =
      (actualStableMarkingDivisorIdeal H).subschemeι :=
  subschemeIsoOfComap_fst _ _ _ (actualStableMarkingDivisorIdeal_familyIso a)

end FamilyIso

end WP.AlgebraicGeometry.MarkedCurves

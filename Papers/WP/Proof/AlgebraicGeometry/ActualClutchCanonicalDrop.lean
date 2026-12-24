import Papers.WP.Proof.AlgebraicGeometry.ActualClutchChartDrop

/-! The canonical model contracts the first mark on all charts at once when no labels remain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable TopologicalSpace SepTree.Cutting
open StableMarkedFamilyOver
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {g : ℕ} (h : 2 < 2 * g) (A : M g 1)

private theorem keeps_one {x : A.base} (hk : Keeps A.family.prestable x) :
    x ∈ actualForgetOnlyMarkStableLocus A.family := by
  intro K _ _ y hy
  let w : Fin 0 → (pt K ⟶ pullback A.family.prestable.projection y) :=
    fun t => fibreMarks A.family.prestable y t.succ
  have he : fibreMarks (actualPointedPrestableForgetLast (n := 0) A.family.prestable) y = w :=
    funext fun t => Fin.elim0 t
  rw [he]
  exact hk K y hy

private theorem relation_one (K : Type) [Field K] [IsAlgClosed K] (y : pt K ⟶ A.base) :
    Relation (actualForgetOnlyMarkPulledComparison A.ground A.family h y)
      (fibreMarks A.family.prestable y 0) := by
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y
    (A.ground ≫ Spec.algebraMap ℚ ℂ)
  intro x z e
  rcases actualForgetOnlyMarkPulledComparison_field_dichotomy A.ground A.family h y with
    hu|⟨C,hc,he⟩
  · exact Or.inl
      ((actualForgetOnlyMarkPulledComparison A.ground A.family h y).homeomorph.injective e)
  exact ((he x z).mp e).imp_right fun hz => ⟨_,C.property.1,hc,hz⟩

def drop_one : Drop A.family where
  old := actualForgetOnlyMarkCanonical_unmarkedStable A.ground A.family h
  c := actualForgetOnlyMarkCanonicalAffineGluedComparison A.ground A.family h
  over_base := actualForgetOnlyMarkCanonicalAffineGluedComparison_over A.ground A.family h
  onto := (actualForgetOnlyMarkCanonicalAffineGluedComparison_properSurjective
    A.ground A.family h).2
  marks t := Fin.elim0 t
  keeps K _ _ y hk := by
    apply (actualForgetOnlyMarkPulledComparison_isIso_iff_range A.ground A.family h y).mpr
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact keeps_one A hk
  desc := by
    intro W f hf
    exact (actualForgetOnlyMarkCanonicalGlued_existsUnique_desc A.ground A.family h f
      (factor (actualForgetOnlyMarkCanonicalAffineGluedComparison_over A.ground A.family h)
        (A.family.prestable.section_eq 0) (relation_one h A) f hf)).exists

def system_one : DropSystem g 0 where
  obj A _ _ := drop_one h A
  map {_ _} _ _ _ _ a := ⟨((forgetPoint h).map a).totalMap, ((forgetPoint h).map a).square,
    ((forgetContraction h).naturality a).symm⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

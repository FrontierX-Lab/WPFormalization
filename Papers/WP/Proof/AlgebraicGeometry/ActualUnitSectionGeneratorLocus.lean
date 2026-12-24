import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedLineSectionRatios
import Papers.WP.Proof.Geometry.ActualLocalizedKernelBetaCoefficients

/-! An actual section in a line frame generates on its original principal
open, which contains the image of each pullback where the section generates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

/-- A genuine endomorphism of the unit line is invertible when its actual
global coefficient is a unit. -/
theorem actualUnitEndomorphism_isIso_of_coefficient_unit {X : Scheme.{0}} (a : unit X ⟶ unit X)
    (h : IsUnit (unitCoefficient a)) : IsIso a := by
  let b := Scalars.multiply X (unitCoefficient a)
  have hb : unitCoefficient b = unitCoefficient a := by
    change (Scalars.multiply X (unitCoefficient a)).app ⊤ (1 : Γ(X, ⊤)) = _
    rw [Scalars.multiply_value]
    have hi : (homOfLE (show (⊤ : X.Opens) ≤ ⊤ from le_top)).op = 𝟙 (op (⊤ : X.Opens)) :=
      Subsingleton.elim _ _
    rw [one_mul, hi, X.presheaf.map_id]
    rfl
  have he : a = b := (actualGlobalUnitSectionEquiv (unit X)).injective hb.symm
  rw [he]
  exact Scalars.multiply_isIso _ _ h

variable {X Y : Scheme.{0}} {M : X.Modules} (e : M ≅ unit X) (t : unit X ⟶ M)

/-- The literal nonvanishing basic open of an actual section in a chosen
genuine line frame. -/
def actualUnitSectionBasicOpen : X.Opens := X.basicOpen (unitCoefficient (t ≫ e.hom))

/-- The actual section is a frame over its genuine nonvanishing open. -/
theorem actualUnitSection_isIso_on_basicOpen :
    IsIso (pull (actualUnitSectionBasicOpen e t).ι t) := by
  let r := unitCoefficient (t ≫ e.hom)
  let U := X.basicOpen r
  let j := U.ι
  let E := unitPullbackIso j
  let P := Scheme.Modules.pullback j
  have hr_eq : j.appTop r = U.topIso.inv (X.presheaf.map (homOfLE le_top).op r) := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv,
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hr : IsUnit (j.appTop r) :=
    hr_eq.symm ▸ (X.toRingedSpace.isUnit_res_basicOpen r).map U.topIso.inv.hom
  let b := E.inv ≫ P.map (t ≫ e.hom) ≫ E.hom
  have hu : IsUnit (unitCoefficient b) := by
    rw [unitCoefficient_pullback]
    exact hr
  have hIso : IsIso b := actualUnitEndomorphism_isIso_of_coefficient_unit b hu
  have hb : b = pull j t ≫ (P.map e.hom ≫ E.hom) := by
    change E.inv ≫ P.map (t ≫ e.hom) ≫ E.hom = (E.inv ≫ P.map t) ≫ P.map e.hom ≫ E.hom
    simp only [P.map_comp, Category.assoc]
  have hComp : IsIso (pull j t ≫ (P.map e.hom ≫ E.hom)) := hb ▸ hIso
  exact IsIso.of_isIso_comp_right (pull j t) (P.map e.hom ≫ E.hom)

/-- Whenever the true pulled-back section is a generator, its whole image
lies in the genuine basic open of the denominator in the chosen frame. -/
theorem actualUnitSection_image_subset_basicOpen (f : Y ⟶ X) [IsIso (pull f t)] :
    Set.range f ⊆ actualUnitSectionBasicOpen e t := by
  let E := unitPullbackIso f
  let P := Scheme.Modules.pullback f
  let b := E.inv ≫ P.map (t ≫ e.hom) ≫ E.hom
  let : IsIso b := by
    have hB : b = pull f t ≫ (P.map e.hom ≫ E.hom) := by
      change E.inv ≫ P.map (t ≫ e.hom) ≫ E.hom = (E.inv ≫ P.map t) ≫ P.map e.hom ≫ E.hom
      simp only [Functor.map_comp, Category.assoc]
    rw [hB]
    infer_instance
  have hb : IsUnit (f.appTop (unitCoefficient (t ≫ e.hom))) := by
    rw [← unitCoefficient_pullback]
    exact (unitIsoCoefficient (asIso b)).isUnit
  rintro _ ⟨y,rfl⟩
  change y ∈ f ⁻¹ᵁ X.basicOpen (unitCoefficient (t ≫ e.hom))
  rw [Scheme.preimage_basicOpen_top, Y.basicOpen_of_isUnit hb]
  trivial

end WP.AlgebraicGeometry.MarkedCurves

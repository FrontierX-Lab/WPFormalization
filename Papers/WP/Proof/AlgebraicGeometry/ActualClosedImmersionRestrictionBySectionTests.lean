import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSchemeSectionTests
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Recovering actual closed-scheme morphisms from jointly detecting tests. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

universe u v

/-- If the composites with all original tests factor through a closed immersion,
the tested morphism itself factors through that same closed immersion. -/
theorem actualClosedImmersion_ideal_le_of_sectionTests {S X Y : Scheme.{u}}
    {ι : Type v} {T : ι → Scheme.{u}} (p : ∀ j, T j ⟶ Y)
    (hp : ActualSchemeSectionTests p) (i : X ⟶ S) (g : Y ⟶ S)
    (f : ∀ j, T j ⟶ X) (hf : ∀ j, f j ≫ i = p j ≫ g) : i.ker ≤ g.ker := by
  change i.ker ≤ Scheme.IdealSheafData.ofIdeals (fun U => RingHom.ker (g.app U).hom)
  apply Scheme.IdealSheafData.le_ofIdeals_iff.mpr
  intro U s hs
  change g.app U s = 0
  apply hp (g ⁻¹ᵁ U.1)
  intro j
  have hZero : (f j ≫ i).app U s = 0 := by
    change (f j).app (i ⁻¹ᵁ U.1) (i.app U s) = 0
    rw [show i.app U s = 0 from i.ideal_ker_le U hs, map_zero]
  exact (congrArg (fun a : T j ⟶ S => a.app U s = 0) (hf j)).mp hZero

/-- The actual lift through the original closed immersion. -/
def actualClosedImmersion_liftOfSectionTests {S X Y : Scheme.{u}}
    {ι : Type v} {T : ι → Scheme.{u}} (p : ∀ j, T j ⟶ Y)
    (hp : ActualSchemeSectionTests p) (i : X ⟶ S) [IsClosedImmersion i] (g : Y ⟶ S)
    (f : ∀ j, T j ⟶ X) (hf : ∀ j, f j ≫ i = p j ≫ g) : Y ⟶ X :=
  IsClosedImmersion.lift i g (actualClosedImmersion_ideal_le_of_sectionTests p hp i g f hf)

@[reassoc (attr := simp)]
theorem actualClosedImmersion_liftOfSectionTests_fac {S X Y : Scheme.{u}}
    {ι : Type v} {T : ι → Scheme.{u}} (p : ∀ j, T j ⟶ Y)
    (hp : ActualSchemeSectionTests p) (i : X ⟶ S) [IsClosedImmersion i] (g : Y ⟶ S)
    (f : ∀ j, T j ⟶ X) (hf : ∀ j, f j ≫ i = p j ≫ g) :
    actualClosedImmersion_liftOfSectionTests p hp i g f hf ≫ i = g :=
  IsClosedImmersion.lift_fac _ _ _

/-- An ambient isomorphism and its inverse restrict to the same actual closed
subscheme if both restrictions are witnessed by the original section tests. -/
def actualClosedImmersion_restrictIsoOfSectionTests {S X : Scheme.{u}}
    {ι : Type v} {T : ι → Scheme.{u}} (p : ∀ j, T j ⟶ X)
    (hp : ActualSchemeSectionTests p) (i : X ⟶ S) [IsClosedImmersion i] (e : S ≅ S)
    (f g : ∀ j, T j ⟶ X)
    (hf : ∀ j, f j ≫ i = p j ≫ i ≫ e.hom) (hg : ∀ j, g j ≫ i = p j ≫ i ≫ e.inv) :
    X ≅ X := by
  let forward := actualClosedImmersion_liftOfSectionTests p hp i (i ≫ e.hom) f fun j => by
    simpa only [Category.assoc] using hf j
  let inverse := actualClosedImmersion_liftOfSectionTests p hp i (i ≫ e.inv) g fun j => by
    simpa only [Category.assoc] using hg j
  have hForward : forward ≫ i = i ≫ e.hom := IsClosedImmersion.lift_fac _ _ _
  have hInverse : inverse ≫ i = i ≫ e.inv := IsClosedImmersion.lift_fac _ _ _
  refine ⟨forward, inverse, ?_, ?_⟩
  · apply (cancel_mono i).mp
    calc
      (forward ≫ inverse) ≫ i = forward ≫ (inverse ≫ i) := Category.assoc _ _ _
      _ = (forward ≫ i) ≫ e.inv := by rw [hInverse, Category.assoc]
      _ = i := by rw [hForward, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = 𝟙 X ≫ i := (Category.id_comp _).symm
  · apply (cancel_mono i).mp
    calc
      (inverse ≫ forward) ≫ i = inverse ≫ (forward ≫ i) := Category.assoc _ _ _
      _ = (inverse ≫ i) ≫ e.hom := by rw [hForward, Category.assoc]
      _ = i := by rw [hInverse, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = 𝟙 X ≫ i := (Category.id_comp _).symm

@[reassoc]
theorem actualClosedImmersion_restrictIsoOfSectionTests_hom {S X : Scheme.{u}}
    {ι : Type v} {T : ι → Scheme.{u}} (p : ∀ j, T j ⟶ X)
    (hp : ActualSchemeSectionTests p) (i : X ⟶ S) [IsClosedImmersion i] (e : S ≅ S)
    (f g : ∀ j, T j ⟶ X)
    (hf : ∀ j, f j ≫ i = p j ≫ i ≫ e.hom) (hg : ∀ j, g j ≫ i = p j ≫ i ≫ e.inv) :
    (actualClosedImmersion_restrictIsoOfSectionTests p hp i e f g hf hg).hom ≫ i =
      i ≫ e.hom :=
  IsClosedImmersion.lift_fac _ _ _

end WP.AlgebraicGeometry.MarkedCurves

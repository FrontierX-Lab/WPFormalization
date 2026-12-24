import Papers.WP.Proof.External.Classical.ActualMovedMemberDescent

/-! The equation of a moved member as a section, and actual evaluation maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Gluing

variable {T Y : Scheme.{0}} (b : Y ⟶ T) (L : T.Modules) {ι : Type}
    (O : ι → T.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))

local notation "G" => Scheme.Modules.pushforward b
local notation "P" => Scheme.Modules.pullback b
local notation "N" => lineStep L
local notation "ρ" => WP.Geometry.SectionConormal.evaluation b

/-- A closed immersion gives an epimorphism of structure modules. -/
theorem closed_evaluation_epi [IsClosedImmersion b] : Epi ρ := by
  let U := SheafOfModules.toSheaf T.ringCatSheaf
  apply Functor.epi_of_epi_map U
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (U.map ρ)).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro V t x hx
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset (U := V) (x := x) hx
  exact ⟨W, hWV, b.app_surjective W hW _, hxW⟩

/-- Use the actual composite map into the surface, even when the finite
cut is nonreduced. -/
theorem evaluation_factors {Z : Scheme.{0}} (i : Z ⟶ T) (u : Z ⟶ Y) (h : u ≫ b = i) :
    ∃ p : cutModule b ⟶ cutModule i, ρ ≫ p = WP.Geometry.SectionConormal.evaluation i := by
  subst i
  let g := (G).map (WP.Geometry.SectionConormal.evaluation u)
  let c := (Scheme.Modules.pushforwardComp u b).app (unit Z)
  refine ⟨g ≫ c.inv, ?_⟩
  ext U t
  rfl

/-- The double dual section of the original equation. -/
def equationSection (y : lineDual L ⟶ unit T) : unit T ⟶ (N).obj (unit T) :=
  (actualGlobalUnitSectionEquiv _).symm (y.over ⊤)

/-- Restriction of this section is zero precisely when the original
equation is killed by the evaluation. -/
theorem equationSection_zero (y : lineDual L ⟶ unit T) {A : T.Modules} (r : unit T ⟶ A) :
    equationSection L y ≫ (N).map r = 0 ↔ y ≫ r = 0 := by
  let E : (unit T ⟶ (N).obj A) ≃ (lineDual L ⟶ A) :=
    (actualGlobalUnitSectionEquiv ((N).obj A)).trans (globalHomEquiv T (lineDual L) A)
  have h : E (equationSection L y ≫ (N).map r) = y ≫ r := by
    change globalHomEquiv T _ _ (Scheme.Modules.Hom.app (twistMap (lineDual L) r) ⊤
      (actualGlobalUnitSectionEquiv ((N).obj (unit T)) (equationSection L y))) = _
    rw [equationSection, Equiv.apply_symm_apply, twistMap_app]
    exact (globalHomEquiv T _ _).apply_symm_apply (y ≫ r)
  have hz : E 0 = 0 := by
    ext U x
    rfl
  rw [← h, ← hz, E.apply_eq_iff_eq]

end WP.NefFoundations.NativeCuts

import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalUnitSectionPullback
import Papers.WP.Proof.Geometry.LocallyFreeModuleHomPullbackIso
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-! A genuine map into an original line yields an original Hom-sheaf
section, with its vanishing verified on the actual pullback module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing
open WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

variable {X : Scheme.{0}} {I M : X.Modules}

/-- Compose into the internal Hom with the actual unit-source section
and the indicated original source map. -/
def actualTwistedLineSectionFromModuleMap (i : I ⟶ unit X) (s : unit X ⟶ M) :
    unit X ⟶ homSheaf X I M :=
  (homUnitIso X (unit X)).inv ≫ mapHom X (unit X) (unit X) i s

set_option maxHeartbeats 1600000 in
-- The original Hom-sheaf unit section has literal coefficient the original module map.
/-- The resulting actual global section represents precisely the
composite of the same two original module morphisms. -/
theorem actualTwistedLineSectionFromModuleMap_globalHom (i : I ⟶ unit X) (s : unit X ⟶ M) :
    globalHomEquiv X I M (actualGlobalUnitSectionEquiv (homSheaf X I M)
      (actualTwistedLineSectionFromModuleMap i s)) = i ≫ s := by
  let U := (⊤ : X.Opens)
  let H := homUnitIso X (unit X)
  let E := unitSectionLinearEquiv X (unit X) U
  have hIdent : H.inv.app U (1 : Γ(X, U)) = (𝟙 ((unit X).over U)) := by
    apply E.injective
    change E (E.symm (1 : Γ(X, U))) = E (𝟙 ((unit X).over U))
    rw [E.apply_symm_apply]
    change (1 : Γ(X, U)) = _
    rfl
  rw [actualGlobalUnitSectionEquiv_apply]
  change globalHomEquiv X I M (((mapHom X (unit X) (unit X) i s).app U)
      (H.inv.app U (1 : Γ(X, U)))) = _
  rw [hIdent]
  change globalHomEquiv X I M (i.over U ≫ 𝟙 _ ≫ s.over U) = _
  rw [Category.id_comp]
  ext V z
  rfl

/-- A nonzero original composite yields a nonzero genuine global
section of the indicated Hom-sheaf twist. -/
theorem actualTwistedLineSectionFromModuleMap_nonzero (i : I ⟶ unit X) (s : unit X ⟶ M)
    (h : i ≫ s ≠ 0) : actualTwistedLineSectionFromModuleMap i s ≠ 0 := by
  intro hz
  apply h
  have ha := actualTwistedLineSectionFromModuleMap_globalHom i s
  rw [hz] at ha
  exact ha.symm

set_option maxHeartbeats 1750000 in
-- Use the actual Hom comparison and its naturality with both original module maps.
/-- On a genuine pullback, the section vanishes if either actual
pulled-back factor is zero, provided its original source ideal line
has genuine local unit frames. -/
theorem actualTwistedLineSectionFromModuleMap_pullback_zero
    {Y : Scheme.{0}} (p : Y ⟶ X) (i : I ⟶ unit X) (s : unit X ⟶ M)
    {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (hI : ∀ j, I.over (U j) ≅ (unit X).over (U j))
    (h : (Scheme.Modules.pullback p).map i = 0 ∨ (Scheme.Modules.pullback p).map s = 0) :
    (Scheme.Modules.pullback p).map (actualTwistedLineSectionFromModuleMap i s) = 0 := by
  let F := Scheme.Modules.pullback p
  let B := WP.Geometry.ModuleHomSheaf.Pullback.comparison p I M
  let _ : IsIso B := comparison_isIso_of_unit_frames X I M p U hU hI
  apply (cancel_mono B).mp
  rw [zero_comp]
  change F.map ((homUnitIso X (unit X)).inv ≫ mapHom X (unit X) (unit X) i s) ≫ B = 0
  rw [Functor.map_comp, Category.assoc, WP.Geometry.ModuleHomSheaf.Pullback.comparison_naturality]
  have hZ : mapHom Y (F.obj (unit X)) (F.obj (unit X)) (F.map i) (F.map s) = 0 := by
    ext V φ
    change (F.map i).over V ≫ φ ≫ (F.map s).over V = 0
    rcases h with hi | hs
    · rw [show F.map i = 0 from hi]
      change 0 ≫ φ ≫ (F.map s).over V = 0
      rw [zero_comp]
    · rw [show F.map s = 0 from hs]
      change (F.map i).over V ≫ φ ≫ 0 = 0
      simp
  rw [hZ, comp_zero, comp_zero]

end WP.AlgebraicGeometry.MarkedCurves

import Papers.WP.Proof.AlgebraicGeometry.NativeStructureSheafOpenRestriction
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.Topology.Sheaves.Abelian

/-! An actual scheme module over a field has its original scalar action
on sections and on the same additive stalks. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

/-- Forget to modules over the genuine base field, retaining the actual
presheaf and all restriction maps. -/
def groundModuleSheafFunctor : X.Modules ⥤ TopCat.Sheaf (ModuleCat K) X :=
  SheafOfModules.forgetToSheafModuleCat X.ringCatSheaf (op ⊤)
    (initialOpOfTerminal isTerminalTop) ⋙
  sheafCompose (Opens.grothendieckTopology X)
    (ModuleCat.restrictScalars (GroundSections.constants q).hom)

variable (M : X.Modules) (x : ↥X)

local notation "F" => ((groundModuleSheafFunctor q).obj M).presheaf
local notation "G" => (Scheme.Modules.toPresheaf X).obj M

/-- The linear stalk has exactly the underlying additive germ of the
same actual scheme module. -/
def groundModuleStalkUnderlyingIso :
    (forget₂ (ModuleCat K) AddCommGrpCat.{0}).obj ((F).stalk x) ≅ (G).stalk x :=
  preservesColimitIso (forget₂ (ModuleCat K) AddCommGrpCat.{0})
    ((OpenNhds.inclusion x).op ⋙ F)

@[reassoc] theorem groundModuleStalkUnderlyingIso_germ (U : X.Opens) (hx : x ∈ U) :
    (forget₂ (ModuleCat K) AddCommGrpCat.{0}).map ((F).germ U x hx) ≫
      (groundModuleStalkUnderlyingIso q M x).hom = (G).germ U x hx :=
  ι_preservesColimitIso_hom _ _ _

theorem groundModuleStalk_subsingleton_of_additive_zero (h : IsZero ((G).stalk x)) :
    Subsingleton ((F).stalk x) := by
  have hZero : IsZero ((forget₂ (ModuleCat K) AddCommGrpCat.{0}).obj ((F).stalk x)) :=
    h.of_iso (groundModuleStalkUnderlyingIso q M x)
  exact AddCommGrpCat.isZero_iff_subsingleton.mp hZero

end WP.AlgebraicGeometry.MarkedCurves

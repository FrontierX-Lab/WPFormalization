import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRingMap
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers

/-! A line-bundle morphism induces the homogeneous coefficient map in actual charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite
open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι : Type} (O : ι → X.Opens)

abbrev Frames (M : X.Modules) (O : ι → X.Opens) :=
  ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i))

variable (F : Frames M O) (G : Frames N O) (a : M ⟶ N)

abbrev change (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j

def value (i : ι) : Γ(X, O i) :=
  actualOpenUnitMapCoefficient ((F i).inv ≫
    (SheafOfModules.overFunctor X.ringCatSheaf (O i)).map a ≫ (G i).hom)

theorem read {U : X.Opens} {i : ι} (hi : U ≤ O i) (s : Γ(M, U)) :
    actualOpenFrameSections (G i) hi (a.app U s) =
      openCoefficientRestriction hi (value O F G a i) * actualOpenFrameSections (F i) hi s := by
  let b := (F i).inv ≫ (SheafOfModules.overFunctor X.ringCatSheaf (O i)).map a ≫ (G i).hom
  let v := actualOpenFrameSections (F i) hi
  have h := actualOpenUnitMap_value b hi (v s)
  change actualOpenFrameSections (G i) hi (a.app U (v.symm (v s))) =
    v s * openCoefficientRestriction hi (value O F G a i) at h
  rw [LinearEquiv.symm_apply_apply, mul_comm] at h
  exact h

private theorem overlap_value (i j : ι) :
    openCoefficientRestriction (inf_le_left : O i ⊓ O j ≤ O i) (value O F G a i) *
      change O F i j = change O G i j *
        openCoefficientRestriction (inf_le_right : O i ⊓ O j ≤ O j) (value O F G a j) := by
  let U := O i ⊓ O j
  let h : U ≤ O j := inf_le_right
  let k : U ≤ O i := inf_le_left
  let s := (actualOpenFrameSections (F j) h).symm 1
  have hs : actualOpenFrameSections (F j) h s = 1 :=
    (actualOpenFrameSections (F j) h).apply_symm_apply _
  have hi : actualOpenFrameSections (F i) k s = change O F i j := by
    rw [actualOpenFrameTransition_sections O F k h, hs, mul_one]
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) _
  have hj : actualOpenFrameSections (G i) k (a.app U s) =
      change O G i j * actualOpenFrameSections (G j) h (a.app U s) := by
    rw [actualOpenFrameTransition_sections O G k h]
    exact congrArg (· * actualOpenFrameSections (G j) h (a.app U s))
      (ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) _)
  rw [read O F G a k, read O F G a h, hi, hs, mul_one] at hj
  exact hj

def mapInFrames :
    actualZariskiLineSectionRing O (change O F) →ₐ[Γ(X, ⊤)]
      actualZariskiLineSectionRing O (change O G) :=
  algebraMapOf O (change O F) (change O G) (value O F G a) (overlap_value O F G a)

theorem mapInFrames_grade (d : ℕ) {x : actualZariskiLineSectionRing O (change O F)}
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    mapInFrames O F G a x ∈ actualZariskiLineSectionRing_grade O (change O G) d :=
  ringMap_mem O _ _ _ (overlap_value O F G a) d hx

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne

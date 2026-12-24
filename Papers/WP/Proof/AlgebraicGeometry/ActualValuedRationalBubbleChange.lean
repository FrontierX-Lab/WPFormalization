import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalBubblePatch
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedEtaleConicPatch
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFibreCover

/-! Transport of a rational tail through a neighbourhood of its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre

variable {K : Type} [Field K] {X' Y' Z' : Scheme.{0}}
local notation "P" => projectiveLine K
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K

open Cutting

section
variable {M : Scheme.{0}} {p : S ⟶ M} (y : T ⟶ M)

/-- Base change of a single distinguished section. -/
abbrev sectionOver (s : M ⟶ S) (hs : s ≫ p = 𝟙 _) : T ⟶ pullback p y :=
  pullback.lift (y ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

@[reassoc]
theorem sectionOver_fst (s : M ⟶ S) (hs : s ≫ p = 𝟙 _) :
    sectionOver y s hs ≫ pullback.fst p y = y ≫ s := pullback.lift_fst _ _ _

@[reassoc]
theorem sectionOver_snd (s : M ⟶ S) (hs : s ≫ p = 𝟙 _) :
    sectionOver y s hs ≫ pullback.snd p y = 𝟙 _ := pullback.lift_snd _ _ _

theorem sectionOver_cart (s : M ⟶ S) (hs : s ≫ p = 𝟙 _) :
    IsPullback (sectionOver y s hs) y (pullback.fst p y) s := by
  apply IsPullback.of_right _ (sectionOver_fst y s hs) (IsPullback.of_hasPullback p y).flip
  rw [sectionOver_snd, hs]
  exact IsPullback.of_horiz_isIso (CommSq.mk (by simp))

theorem sectionOver_comp {q : U ⟶ M} (a : S ⟶ U) (ha : a ≫ q = p)
    {s : M ⟶ S} {u : M ⟶ U} (hs : s ≫ p = 𝟙 _) (hu : u ≫ q = 𝟙 _) (e : s ≫ a = u) :
    sectionOver y s hs ≫ fibreMap y a ha = sectionOver y u hu := by
  apply pullback.hom_ext
  · rw [Category.assoc, fibreMap_fst, sectionOver_fst_assoc,e,sectionOver_fst]
  rw [Category.assoc, fibreMap_snd,sectionOver_snd,sectionOver_snd]

/-- The two charts of a modification commute with any base change. -/
def Patch.over {a : U ⟶ S} {w : V ⟶ S} {g : W ⟶ U} (p : S ⟶ M)
    (D : Patch a w g) : Patch
      (fibreMap y a (show a ≫ p = a ≫ p from rfl))
      (fibreMap y w (show w ≫ p = w ≫ p from rfl))
      (fibreMap y g (show g ≫ a ≫ p = g ≫ a ≫ p from rfl)) where
  src := pullback (D.down ≫ p) y
  down := fibreMap y D.down rfl
  inside := fibreMap y D.inside (by rw [← Category.assoc, ← D.inner.w, Category.assoc])
  outside := fibreMap y D.outside (by rw [← Category.assoc, ← D.outer.w, Category.id_comp])
  inner := by
    apply IsPullback.of_bot _ _ (fibreMap_pullback y D.down rfl)
    · rw [fibreMap_fst,fibreMap_fst]
      exact (fibreMap_pullback y g rfl).paste_vert D.inner
    apply pullback.hom_ext
    · simp only [Category.assoc, fibreMap_fst, fibreMap_fst_assoc, D.inner.w]
    simp only [Category.assoc, fibreMap_snd]
  outer := by
    apply IsPullback.of_bot _ _ (fibreMap_pullback y D.down rfl)
    · rw [fibreMap_fst,fibreMap_fst]
      exact (IsPullback.of_horiz_isIso (CommSq.mk (by simp))).paste_vert D.outer
    apply pullback.hom_ext
    · simp only [Category.id_comp, Category.assoc, fibreMap_fst, fibreMap_fst_assoc,
        ← D.outer.w]
    simp only [Category.id_comp, Category.assoc, fibreMap_snd]

theorem openOver (a : U ⟶ S) [IsOpenImmersion a] (p : S ⟶ M) :
    IsOpenImmersion (fibreMap y a (show a ≫ p = a ≫ p from rfl)) :=
  MorphismProperty.of_isPullback (fibreMap_pullback y a rfl).flip inferInstance

end

end WP.AlgebraicGeometry.MarkedCurves.SepTree

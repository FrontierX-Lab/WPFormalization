import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFibreCover
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedRelativeProduct

/-! A closed union defined by the two graph ideals commutes with base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

open Cutting

namespace Gluing

variable {r : Z ⟶ S} (D : Gluing p q a b r i j)

private theorem fibre_closed (y : T ⟶ S) (u : X ⟶ Z) [IsClosedImmersion u]
    (hu : u ≫ r = p) : IsClosedImmersion (fibreMap y u hu) :=
  MorphismProperty.of_isPullback (fibreMap_pullback y u hu).flip
    (inferInstance : IsClosedImmersion u)

private theorem fibre_kernel (y : T ⟶ S) (u : X ⟶ Z) [IsClosedImmersion u]
    {s : W ⟶ S} (w : Z ⟶ W) [IsClosedImmersion w] (hu : u ≫ r = p)
    (hw : w ≫ s = r) :
    (u ≫ w).ker.comap (pullback.fst s y) = (fibreMap y u hu ≫ fibreMap y w hw).ker :=
  ker_pull ((fibreMap_pullback y u hu).paste_horiz (fibreMap_pullback y w hw))

def change (y : T ⟶ S) :
    Gluing (pullback.snd p y) (pullback.snd q y)
      (changeSection y D.sec_a) (changeSection y D.sec_b) (pullback.snd r y)
      (fibreMap y i D.over_i) (fibreMap y j D.over_j) where
  ambient := pullback (D.left ≫ p) y
  left := fibreMap y D.left rfl
  right := fibreMap y D.right D.square.w.symm
  square := product_change D.square y
  inc := fibreMap y D.inc D.base
  closed := fibre_closed y _ _
  first := by let _ := D.first; exact fibre_closed y _ _
  second := by let _ := D.second; exact fibre_closed y _ _
  base := by rw [fibreMap_snd, fibreMap_snd]
  over_i := fibreMap_snd _ _ _
  over_j := fibreMap_snd _ _ _
  sec_a := section_snd _ _
  sec_b := section_snd _ _
  ll := by
    apply pullback.hom_ext
    · simp only [Category.assoc, fibreMap_fst, fibreMap_fst_assoc, Category.id_comp,
        ← Category.assoc i D.inc, D.ll, Category.comp_id]
    · simp only [Category.assoc, fibreMap_snd, Category.id_comp]
  lr := by
    apply pullback.hom_ext
    · simp only [Category.assoc, fibreMap_fst, fibreMap_fst_assoc, section_fst,
        ← Category.assoc i D.inc, D.lr, pullback.condition_assoc]
    · simp only [Category.assoc, fibreMap_snd, section_snd, Category.comp_id]
  rr := by
    apply pullback.hom_ext
    · simp only [Category.assoc, fibreMap_fst, fibreMap_fst_assoc, Category.id_comp,
        ← Category.assoc j D.inc, D.rr, Category.comp_id]
    · simp only [Category.assoc, fibreMap_snd, Category.id_comp]
  rl := by
    apply pullback.hom_ext
    · simp only [Category.assoc, fibreMap_fst, fibreMap_fst_assoc, section_fst,
        ← Category.assoc j D.inc, D.rl, pullback.condition_assoc]
    · simp only [Category.assoc, fibreMap_snd, section_snd, Category.comp_id]
  equation := by
    let _ := D.first
    let _ := D.second
    rw [← ker_pull (fibreMap_pullback y D.inc D.base), D.equation, inverse_mul,
      fibre_kernel y i D.inc D.over_i D.base, fibre_kernel y j D.inc D.over_j D.base]

end Gluing

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

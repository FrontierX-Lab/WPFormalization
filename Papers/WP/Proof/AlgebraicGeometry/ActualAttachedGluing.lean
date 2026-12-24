import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedValuationFlat
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFinitePresentation

/-! Join two proper schemes along sections inside their relative product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z T U W : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {f : Z ⟶ X} {g : Z ⟶ Y}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z}

/-- A closed union inside the actual product, with its scheme structure fixed
by the product of the two graph ideals. -/
structure Gluing (p : X ⟶ S) (q : Y ⟶ S) (a : S ⟶ X) (b : S ⟶ Y)
    (r : Z ⟶ S) (i : X ⟶ Z) (j : Y ⟶ Z) where
  ambient : Scheme.{0}
  left : ambient ⟶ X
  right : ambient ⟶ Y
  square : IsPullback left right p q
  inc : Z ⟶ ambient
  closed : IsClosedImmersion inc
  first : IsClosedImmersion i
  second : IsClosedImmersion j
  base : inc ≫ left ≫ p = r
  over_i : i ≫ r = p
  over_j : j ≫ r = q
  sec_a : a ≫ p = 𝟙 S
  sec_b : b ≫ q = 𝟙 S
  ll : (i ≫ inc) ≫ left = 𝟙 X
  lr : (i ≫ inc) ≫ right = p ≫ b
  rr : (j ≫ inc) ≫ right = 𝟙 Y
  rl : (j ≫ inc) ≫ left = q ≫ a
  equation : inc.ker = (i ≫ inc).ker * (j ≫ inc).ker

attribute [instance] Gluing.closed

theorem exists_gluing [IsSeparated p] [IsSeparated q]
    (ha : a ≫ p = 𝟙 S) (hb : b ≫ q = 𝟙 S) :
    ∃ (Z : Scheme.{0}) (r : Z ⟶ S) (i : X ⟶ Z) (j : Y ⟶ Z),
      Nonempty (Gluing p q a b r i j) := by
  let f := pullback.fst p q
  let g := pullback.snd p q
  let l := pullback.lift (𝟙 X) (p ≫ b) (by rw [Category.assoc, hb, Category.id_comp,
    Category.comp_id] : (𝟙 X) ≫ p = (p ≫ b) ≫ q)
  let t := pullback.lift (q ≫ a) (𝟙 Y) (by rw [Category.assoc, ha, Category.id_comp,
    Category.comp_id] : (q ≫ a) ≫ p = (𝟙 Y) ≫ q)
  have hl : l ≫ f = 𝟙 _ := pullback.lift_fst _ _ _
  have ht : t ≫ g = 𝟙 _ := pullback.lift_snd _ _ _
  let _ : IsClosedImmersion (l ≫ f) := by rw [hl]; infer_instance
  let _ : IsClosedImmersion (t ≫ g) := by rw [ht]; infer_instance
  let _ := IsClosedImmersion.of_comp l f
  let _ := IsClosedImmersion.of_comp t g
  let I := l.ker * t.ker
  let w := I.subschemeι
  have hw : w.ker = l.ker * t.ker := ker_subschemeι _
  have hle : I ≤ l.ker ⊓ t.ker := by
    intro A
    exact Ideal.mul_le_inf
  let u := IsClosedImmersion.lift w l (hw.le.trans (hle.trans inf_le_left))
  let v := IsClosedImmersion.lift w t (hw.le.trans (hle.trans inf_le_right))
  have hu : u ≫ w = l := IsClosedImmersion.lift_fac _ _ _
  have hv : v ≫ w = t := IsClosedImmersion.lift_fac _ _ _
  let _ : IsClosedImmersion (u ≫ w) := by rw [hu]; infer_instance
  let _ : IsClosedImmersion (v ≫ w) := by rw [hv]; infer_instance
  refine ⟨_, w ≫ f ≫ p, u, v, ⟨⟨_, f, g, .of_hasPullback _ _, w, inferInstance,
    IsClosedImmersion.of_comp u w, IsClosedImmersion.of_comp v w, rfl, ?_, ?_, ha, hb,
    ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, hu, ← Category.assoc, hl, Category.id_comp]
  · rw [← Category.assoc, hv, show f ≫ p = g ≫ q from pullback.condition, ← Category.assoc,
      ht, Category.id_comp]
  · rwa [hu]
  · rw [hu]; exact pullback.lift_snd _ _ _
  · rwa [hv]
  · rw [hv]; exact pullback.lift_fst _ _ _
  · rwa [hu,hv]

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

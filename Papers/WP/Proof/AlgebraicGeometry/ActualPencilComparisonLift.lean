import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonRepresent

/-! Lift the comparison point while preserving a prescribed frame and the original marked curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

open PencilGrad Variation

local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n m : ℕ} {hr : 2 < 2 * g + n}
    {P Y S : Scheme.{0}} {F : StableMarkedCurveFamily K g n}
    (C : MarkedChartSpan (𝟙 K) (models hr m).ground F (models hr m).family P)
    {j : Y ⟶ F.prestable.curve} {p : Y ⟶ S} {r : S ⟶ K}
    (H : IsPullback j p F.prestable.projection r)

local notation "M" => models hr m
local notation "D" => ordered m g n
local notation "E" => universalParameter m g

variable {A : Type} [CommRing A] [Algebra ℂ A] {q : Y ⟶ Spec (CommRingCat.of A)}
    (J : IsPullback j q F.prestable.projection (Spec.algebraMap ℂ A))
    (x : Points C (Spec.algebraMap ℂ A))

variable {Z : Scheme.{0}} {k : Z ⟶ F.prestable.curve}
    {B : Type} [CommRing B] [Algebra ℂ B] {q' : Z ⟶ Spec (CommRingCat.of B)}
    (J' : IsPullback k q' F.prestable.projection (Spec.algebraMap ℂ B))
    {u : Z ⟶ Y} (ρ : A →ₐ[ℂ] B) (hu : u ≫ j = k) (ha : u ≫ q = q' ≫ specArrow ρ)
    (y : Points C (Spec.algebraMap ℂ B))

include hu ha in
theorem mark_reduce (l : Fin n) : specArrow ρ ≫ mark J l = mark J' l ≫ u := by
  apply J.hom_ext
  · rw [Category.assoc, mark_left, ← Category.assoc, specArrow_over,
      Category.assoc, hu, mark_left]
  · rw [Category.assoc, mark_down, Category.comp_id, Category.assoc, ha, mark_down_assoc]

include hu ha in
theorem lift_frame (hc : C.Universal) (hs : Surjective (specArrow ρ))
    (W : Frames q m g) (hw : Reduces u (read C J' y).2 W.2) :
    ∃ x : Points C (Spec.algebraMap ℂ A), specArrow ρ ≫ x.val = y.val ∧ read C J x = W := by
  obtain ⟨v, hv, hV⟩ := W.2.universal_pullback (W.2.point rfl) rfl
  let a := specArrow (W.2.point rfl)
  have H' : IsPullback v q (PencilGrad.family m g) a := hv
  have hb : specArrow ρ ≫ a = base C y := by
    rw [← read_base C J' y, ← hw.point ρ ha rfl]
    exact (Spec.map_comp (CommRingCat.ofHom (W.2.point rfl).toRingHom)
      (CommRingCat.ofHom ρ.toRingHom)).symm
  have ht : u ≫ v = total C J' y := by
    apply (hw.comp hV).hom_ext (read_reduces C J' y)
    change (u ≫ v) ≫ PencilGrad.family m g = total C J' y ≫ PencilGrad.family m g
    rw [Category.assoc, H'.w, ← Category.assoc, ha, Category.assoc, hb, (table_pull C J' y).w]
  have hm (l) : specArrow ρ ≫ mark J l ≫ v =
      (y.val ≫ C.right) ≫ inclusion hr m ≫ (D).point l := by
    rw [← Category.assoc, mark_reduce J J' ρ hu ha, Category.assoc, ht, point_marks]
  obtain ⟨c, hd, hmk⟩ := ordered_map J H' hs (y.val ≫ C.right)
    (by rw [Category.assoc]; exact hb) hm
  obtain ⟨z, hcz, hz⟩ := represent C J H' hc (specArrow_over _) c hd hmk
  refine ⟨z, ?_, ?_⟩
  · let t : Points C (Spec.algebraMap ℂ B) :=
      ⟨specArrow ρ ≫ z.val, by rw [Category.assoc, z.property, specArrow_over]⟩
    apply congrArg Subtype.val (show t = y from ?_)
    apply faithful C J' t y hc
    · rw [← base_comp C (x := z) (y := t) (b := specArrow ρ) rfl, base,
        ← Category.assoc z.val, hcz, hd]
      exact hb
    · rw [← total_comp C J J' hu ha (x := z) (y := t) rfl, hz, ht]
  · have hr' := read_reduces C J z
    rw [hz] at hr'
    exact pull_unique hr' hV

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

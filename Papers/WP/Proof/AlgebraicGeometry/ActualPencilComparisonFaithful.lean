import Papers.WP.Proof.AlgebraicGeometry.ActualPencilComparisonReadout

/-! Recovery of a comparison point from its base and total table maps. -/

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

variable (x y : Points C r)

def span : MarkedChartSpan (𝟙 K) (M).ground F (M).family S where
  curve := Y
  projection := p
  left := r
  right := x.val ≫ C.right
  comm := by rw [Category.assoc, ← C.comm, ← Category.assoc, x.property]
  toLeft := j
  toRight := lift C H x ≫ C.toRight
  leftCart := H
  rightCart := (lift_square C H x).paste_horiz C.rightCart
  marks := mark H
  section_eq := mark_down H
  leftMarks := mark_left H
  rightMarks k := by rw [← Category.assoc, mark_lift, Category.assoc, C.rightMarks, Category.assoc]

theorem ordered_unique {a b : S ⟶ (M).base}
    (h : a ≫ baseTable hr m = b ≫ baseTable hr m)
    (he : ∀ k, a ≫ inclusion hr m ≫ (D).point k = b ≫ inclusion hr m ≫ (D).point k) :
    a = b := by
  let v := fun k => a ≫ inclusion hr m ≫ (D).point k
  have hv (k) : v k ≫ PencilGrad.family m g = a ≫ baseTable hr m := by
    rw [show v k = _ from rfl, Category.assoc, Category.assoc, (D).point_base]
  apply (cancel_mono (inclusion hr m)).mp
  exact ((D).factors _ v hv).unique
    ⟨Category.assoc _ _ _, fun _ => Category.assoc _ _ _⟩
    ⟨(Category.assoc _ _ _).trans h.symm, fun k => (Category.assoc _ _ _).trans (he k).symm⟩

include H in
theorem faithful (hc : C.Universal) (hb : base C x = base C y)
    (ht : total C H x = total C H y) : x = y := by
  have ha : x.val ≫ C.right = y.val ≫ C.right := by
    refine ordered_unique (hr := hr) (m := m) ?_ ?_
    · rw [Category.assoc, Category.assoc]
      exact hb
    · intro k
      rw [← point_marks C H x, ← point_marks C H y, ht]
  have hw : lift C H x ≫ C.toRight = lift C H y ≫ C.toRight := by
    apply (table_square hr m).hom_ext
    · rw [Category.assoc, Category.assoc]
      exact ht
    · rw [Category.assoc, Category.assoc, C.rightCart.w, lift_down_assoc, lift_down_assoc,
        ha]
  apply Subtype.ext
  apply (hc (span C H x)).unique
  · exact ⟨x.property, rfl, _, lift_down C H x, lift_left C H x, rfl⟩
  · exact ⟨y.property, ha.symm, _, lift_down C H y, lift_left C H y, hw.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameClassification
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMarkedExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilUniversalReduction

/-! Read the unmarked table from a point of the represented comparison. -/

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

abbrev Points (r : S ⟶ K) := {x : S ⟶ P // x ≫ C.left = r}

variable (x : Points C r)

def lift : Y ⟶ C.curve :=
  C.leftCart.lift j (p ≫ x.val) (by rw [Category.assoc, x.property, H.w])

@[reassoc]
theorem lift_left : lift C H x ≫ C.toLeft = j := C.leftCart.lift_fst _ _ _

@[reassoc]
theorem lift_down : lift C H x ≫ C.projection = p ≫ x.val := C.leftCart.lift_snd _ _ _

theorem lift_square : IsPullback (lift C H x) p C.projection x.val := by
  apply IsPullback.of_right _ (lift_down C H x) C.leftCart
  rw [lift_left, x.property]
  exact H

abbrev total := lift C H x ≫ C.toRight ≫ curveTable hr m
abbrev base := x.val ≫ C.right ≫ baseTable hr m

theorem table_pull : IsPullback (total C H x) p (PencilGrad.family m g) (base C x) :=
  (lift_square C H x).paste_horiz (C.rightCart.paste_horiz (table_square hr m))

theorem base_ground : base C x ≫ Spec.algebraMap ℂ (param m g) = r := by
  rw [base, Category.assoc, Category.assoc, ← table_ground, ← C.comm, Category.comp_id, x.property]

def mark (H : IsPullback j p F.prestable.projection r) (k : Fin n) : S ⟶ Y :=
  H.lift (r ≫ F.prestable.marks k) (𝟙 S)
    (by rw [Category.assoc, F.prestable.section_eq, Category.comp_id, Category.id_comp])

@[reassoc]
theorem mark_left (k : Fin n) : mark H k ≫ j = r ≫ F.prestable.marks k := H.lift_fst _ _ _

@[reassoc]
theorem mark_down (k : Fin n) : mark H k ≫ p = 𝟙 S := H.lift_snd _ _ _

theorem mark_lift (k : Fin n) : mark H k ≫ lift C H x = x.val ≫ C.marks k := by
  apply C.leftCart.hom_ext
  · rw [Category.assoc, lift_left, mark_left, Category.assoc, C.leftMarks,
      ← Category.assoc, x.property]
  · rw [Category.assoc, lift_down, mark_down_assoc, Category.assoc,
      C.section_eq, Category.comp_id]

theorem point_marks (k : Fin n) :
    mark H k ≫ total C H x = (x.val ≫ C.right) ≫ inclusion hr m ≫ (D).point k := by
  rw [total, ← Category.assoc, mark_lift, Category.assoc, ← Category.assoc (C.marks k),
    C.rightMarks, Category.assoc, table_marks, Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

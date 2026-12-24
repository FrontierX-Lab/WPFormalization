import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartArbitraryBaseChange

/-! A change of the test family along an isomorphism preserves the comparison span. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

open WP.Geometry.Prestable
local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} {q : T ⟶ ground} {p : S ⟶ ground}
    {G H : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}

namespace MarkedChartSpan

variable (C : MarkedChartSpan q p G F W)
    (a : MarkedFamilyIso G.prestable.projection H.prestable.projection
      G.prestable.marks H.prestable.marks)

/-- Transport the left curve target without changing the comparison scheme. -/
def changeTest : MarkedChartSpan q p H F W where
  curve := C.curve
  projection := C.projection
  left := C.left
  right := C.right
  comm := C.comm
  toLeft := C.toLeft ≫ a.iso.hom
  toRight := C.toRight
  leftCart := by
    have he : IsPullback a.iso.hom G.prestable.projection H.prestable.projection (𝟙 T) :=
      IsPullback.of_horiz_isIso ⟨a.hom_over.trans (Category.comp_id _).symm⟩
    simpa only [Category.comp_id] using C.leftCart.paste_horiz he
  rightCart := C.rightCart
  marks := C.marks
  section_eq := C.section_eq
  leftMarks i := by rw [← Category.assoc, C.leftMarks, Category.assoc, a.marks]
  rightMarks := C.rightMarks

theorem universal_changeTest (hc : C.Universal) : (C.changeTest a).Universal := by
  intro U B
  have h (k : U ⟶ W) : B.Factors (C.changeTest a) k ↔ (B.changeTest a.symm).Factors C k := by
    constructor
    · rintro ⟨hl, hr, z, hz, he, hd⟩
      change z ≫ C.toLeft ≫ a.iso.hom = B.toLeft at he
      refine ⟨hl, hr, z, hz, ?_, hd⟩
      change z ≫ C.toLeft = B.toLeft ≫ a.iso.inv
      rw [← he, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · rintro ⟨hl, hr, z, hz, he, hd⟩
      change z ≫ C.toLeft = B.toLeft ≫ a.iso.inv at he
      refine ⟨hl, hr, z, hz, ?_, hd⟩
      change z ≫ C.toLeft ≫ a.iso.hom = B.toLeft
      rw [← Category.assoc, he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (existsUnique_congr h).mpr (hc _)

end MarkedChartSpan
end WP.AlgebraicGeometry.MarkedCurves

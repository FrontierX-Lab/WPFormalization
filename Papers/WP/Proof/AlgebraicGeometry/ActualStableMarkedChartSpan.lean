import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroOpenChart

/-! Universal Cartesian spans for comparisons of two actual marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

/-- A common Cartesian family over W with all markings agreeing over the two targets. -/
structure MarkedChartSpan (W : Scheme.{0}) where
  curve : Scheme.{0}
  projection : curve ⟶ W
  left : W ⟶ T
  right : W ⟶ S
  comm : left ≫ q = right ≫ p
  toLeft : curve ⟶ G.prestable.curve
  toRight : curve ⟶ F.prestable.curve
  leftCart : IsPullback toLeft projection G.prestable.projection left
  rightCart : IsPullback toRight projection F.prestable.projection right
  marks : Fin n → (W ⟶ curve)
  section_eq : ∀ i, marks i ≫ projection = 𝟙 W
  leftMarks : ∀ i, marks i ≫ toLeft = left ≫ G.prestable.marks i
  rightMarks : ∀ i, marks i ≫ toRight = right ≫ F.prestable.marks i

namespace MarkedChartSpan

variable {q p G F} (C : MarkedChartSpan q p G F W) (D : MarkedChartSpan q p G F V)

/-- A map of the bases lifts to a comparison of the spans over both targets. -/
def Factors (k : W ⟶ V) : Prop :=
  k ≫ D.left = C.left ∧ k ≫ D.right = C.right ∧
    ∃ z : C.curve ⟶ D.curve, z ≫ D.projection = C.projection ≫ k ∧
      z ≫ D.toLeft = C.toLeft ∧ z ≫ D.toRight = C.toRight

/-- The represented comparison, expressed in terms of its maps of actual curves. -/
def Universal : Prop :=
  ∀ {U : Scheme.{0}} (B : MarkedChartSpan q p G F U), ∃! k, B.Factors C k

theorem factors_self : C.Factors C (𝟙 W) :=
  ⟨Category.id_comp _, Category.id_comp _, 𝟙 _, (Category.id_comp _).trans
    (Category.comp_id _).symm, Category.id_comp _, Category.id_comp _⟩

theorem Factors.trans {U : Scheme.{0}} {C : MarkedChartSpan q p G F W}
    {D : MarkedChartSpan q p G F V} {B : MarkedChartSpan q p G F U}
    {k : W ⟶ V} {l : V ⟶ U} (h : C.Factors D k) (e : D.Factors B l) :
    C.Factors B (k ≫ l) := by
  obtain ⟨hk, hk', z, hz, hz₁, hz₂⟩ := h
  obtain ⟨hl, hl', a, ha, ha₁, ha₂⟩ := e
  refine ⟨by rw [Category.assoc, hl, hk], by rw [Category.assoc, hl', hk'], z ≫ a,
    ?_, ?_, ?_⟩
  · rw [Category.assoc, ha, ← Category.assoc, hz, Category.assoc]
  · rw [Category.assoc, ha₁, hz₁]
  · rw [Category.assoc, ha₂, hz₂]

/-- Comparison of any two universal spans is an actual isomorphism over both bases. -/
theorem exists_iso (hC : C.Universal) (hD : D.Universal) :
    ∃ k : W ≅ V, k.hom ≫ D.left = C.left ∧ k.hom ≫ D.right = C.right := by
  obtain ⟨k, hk, _⟩ := hD C
  obtain ⟨l, hl, _⟩ := hC D
  exact ⟨⟨k, l, (hC C).unique (hk.trans hl) C.factors_self,
    (hD D).unique (hl.trans hk) D.factors_self⟩, hk.1, hk.2.1⟩

/-- Any map of the spans furthermore respects the common sections. -/
theorem factors_marks (k : W ⟶ V) (hk : k ≫ D.left = C.left)
    (z : C.curve ⟶ D.curve) (hz : z ≫ D.projection = C.projection ≫ k)
    (hl : z ≫ D.toLeft = C.toLeft) (i : Fin n) :
    C.marks i ≫ z = k ≫ D.marks i := by
  apply D.leftCart.hom_ext
  · rw [Category.assoc, hl, C.leftMarks, Category.assoc, D.leftMarks, ← Category.assoc, hk]
  · rw [Category.assoc, hz, ← Category.assoc, C.section_eq, Category.id_comp,
      Category.assoc, D.section_eq, Category.comp_id]

section Product

local notation "l" => pullback.fst q p
local notation "r" => pullback.snd q p

/-- The pair of base maps into the product. -/
abbrev overPair : Over (pullback q p) := Over.mk (pullback.lift C.left C.right C.comm)

theorem over_left : C.overPair.hom ≫ l = C.left := pullback.lift_fst _ _ _

theorem over_right : C.overPair.hom ≫ r = C.right := pullback.lift_snd _ _ _

/-- The direct map to the left family over the product. -/
def toProductLeft : C.curve ⟶ pullback G.prestable.projection l :=
  pullback.lift C.toLeft (C.projection ≫ C.overPair.hom) (by
    rw [C.leftCart.w, Category.assoc, C.over_left])

/-- The direct map to the right family over the product. -/
def toProductRight : C.curve ⟶ pullback F.prestable.projection r :=
  pullback.lift C.toRight (C.projection ≫ C.overPair.hom) (by
    rw [C.rightCart.w, Category.assoc, C.over_right])

theorem productLeft_fst : C.toProductLeft ≫ pullback.fst G.prestable.projection l = C.toLeft :=
  pullback.lift_fst _ _ _

theorem productLeft_snd : C.toProductLeft ≫ pullback.snd G.prestable.projection l =
    C.projection ≫ C.overPair.hom := pullback.lift_snd _ _ _

theorem productRight_fst : C.toProductRight ≫ pullback.fst F.prestable.projection r = C.toRight :=
  pullback.lift_fst _ _ _

theorem productRight_snd : C.toProductRight ≫ pullback.snd F.prestable.projection r =
    C.projection ≫ C.overPair.hom := pullback.lift_snd _ _ _

theorem productLeft_cart : IsPullback C.toProductLeft C.projection
    (pullback.snd G.prestable.projection l) C.overPair.hom := by
  apply IsPullback.of_right _ C.productLeft_snd (IsPullback.of_hasPullback _ _)
  rw [C.productLeft_fst, C.over_left]
  exact C.leftCart

theorem productRight_cart : IsPullback C.toProductRight C.projection
    (pullback.snd F.prestable.projection r) C.overPair.hom := by
  apply IsPullback.of_right _ C.productRight_snd (IsPullback.of_hasPullback _ _)
  rw [C.productRight_fst, C.over_right]
  exact C.rightCart

theorem productLeft_marks (i : Fin n) : C.marks i ≫ C.toProductLeft =
    C.overPair.hom ≫ (cartesianStableFamily G l).prestable.marks i := by
  apply pullback.hom_ext
  · rw [Category.assoc, C.productLeft_fst, C.leftMarks, Category.assoc]
    rw [show (cartesianStableFamily G l).prestable.marks i ≫ pullback.fst _ _ =
      l ≫ G.prestable.marks i from cartesianMarks_fst _ _ _ G.prestable.section_eq i,
      ← Category.assoc, C.over_left]
  · rw [Category.assoc, C.productLeft_snd, ← Category.assoc, C.section_eq, Category.id_comp,
      Category.assoc, show (cartesianStableFamily G l).prestable.marks i ≫ pullback.snd _ _ =
        𝟙 _ from cartesianMarks_snd _ _ _ G.prestable.section_eq i, Category.comp_id]

theorem productRight_marks (i : Fin n) : C.marks i ≫ C.toProductRight =
    C.overPair.hom ≫ (cartesianStableFamily F r).prestable.marks i := by
  apply pullback.hom_ext
  · rw [Category.assoc, C.productRight_fst, C.rightMarks, Category.assoc]
    rw [show (cartesianStableFamily F r).prestable.marks i ≫ pullback.fst _ _ =
      r ≫ F.prestable.marks i from cartesianMarks_fst _ _ _ F.prestable.section_eq i,
      ← Category.assoc, C.over_right]
  · rw [Category.assoc, C.productRight_snd, ← Category.assoc, C.section_eq, Category.id_comp,
      Category.assoc, show (cartesianStableFamily F r).prestable.marks i ≫ pullback.snd _ _ =
        𝟙 _ from cartesianMarks_snd _ _ _ F.prestable.section_eq i, Category.comp_id]

end Product
end MarkedChartSpan
end WP.AlgebraicGeometry.MarkedCurves

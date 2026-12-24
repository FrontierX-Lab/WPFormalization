import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRankSmooth

/-! Motions of the new point over a fixed curve, transported along Cartesian comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Position

open Jet (D red)

variable {F : StableMarkedCurveFamily k g n} {A B : Family g n} {W : Scheme.{0}}

def Moves (F : StableMarkedCurveFamily k g n) (A : Family g n)
    (a : D ⟶ A.base) (b : D ⟶ A.family.prestable.curve) : Prop :=
  ∃ (C : MarkedChartSpan (𝟙 k) A.ground F A.family D) (v : D ⟶ C.curve),
    C.left = Jet.base ∧ C.right = a ∧ v ≫ C.projection = 𝟙 _ ∧ v ≫ C.toRight = b ∧
    v ≫ C.toLeft ≠ Jet.base ≫ red ≫ v ≫ C.toLeft

theorem Moves.transport {a : D ⟶ A.base} {b : D ⟶ A.family.prestable.curve}
    (h : Moves F A a b) (L : MarkedChartSpan A.ground B.ground A.family B.family W)
    (y : D ⟶ W) (u : D ⟶ L.curve) (hy : y ≫ L.left = a) (hu : u ≫ L.projection = y)
    (hb : u ≫ L.toLeft = b) : Moves F B (y ≫ L.right) (u ≫ L.toRight) := by
  obtain ⟨C,v,hl,hr,hv,he,hn⟩ := h
  have hc : C.right = y ≫ L.left := hr.trans hy.symm
  let m := L.leftCart.lift C.toRight (C.projection ≫ y)
    (by rw [Category.assoc,← hc,C.rightCart.w])
  have h₁ : m ≫ L.toLeft = C.toRight := L.leftCart.lift_fst _ _ _
  have h₂ : m ≫ L.projection = C.projection ≫ y := L.leftCart.lift_snd _ _ _
  have hm : IsPullback m C.projection L.projection y := by
    apply IsPullback.of_right _ h₂ L.leftCart
    rw [h₁,← hc]
    exact C.rightCart
  have h₃ (i : Fin n) : C.marks i ≫ m = y ≫ L.marks i := by
    apply L.leftCart.hom_ext
    · rw [Category.assoc,h₁,C.rightMarks,hc,Category.assoc,Category.assoc,L.leftMarks]
    rw [Category.assoc,h₂,← Category.assoc,C.section_eq,Category.id_comp,
      Category.assoc,L.section_eq,Category.comp_id]
  let C' : MarkedChartSpan (𝟙 k) B.ground F B.family D := {
    curve := C.curve
    projection := C.projection
    left := C.left
    right := y ≫ L.right
    comm := by rw [C.comm,hc,Category.assoc,L.comm,Category.assoc]
    toLeft := C.toLeft
    toRight := m ≫ L.toRight
    leftCart := C.leftCart
    rightCart := hm.paste_horiz L.rightCart
    marks := C.marks
    section_eq := C.section_eq
    leftMarks := C.leftMarks
    rightMarks := fun i => by rw [← Category.assoc,h₃,Category.assoc,L.rightMarks,Category.assoc] }
  have h₄ : v ≫ m = u := by
    apply L.leftCart.hom_ext
    · rw [Category.assoc,h₁,he,hb]
    rw [Category.assoc,h₂,← Category.assoc,hv,Category.id_comp,hu]
  exact ⟨C',v,hl,rfl,hv,(Category.assoc _ _ _).symm.trans (congrArg (· ≫ L.toRight) h₄),hn⟩

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

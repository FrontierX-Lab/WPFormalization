import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionMark
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionRigidity

/-! Compatibility of old-point movement with changes of source charts. -/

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

variable {F : StableMarkedCurveFamily k g n} {A B : Family g (n + 1)} {W : Scheme.{0}}

theorem on_span [IsAffine A.base] [IsReduced A.base] [IsAffine B.base] [IsReduced B.base]
    (hr : 2 < 2 * g + n) (L : MarkedChartSpan A.ground B.ground A.family B.family W)
    [IsAffine W] [Etale L.left] (y : D ⟶ W)
    (h : MovingMark hr A F (y ≫ L.left)) : MovingMark hr B F (y ≫ L.right) := by
  let _ := actualEtale_isReduced L.left
  let _ := LocallyOfFiniteType.isLocallyNoetherian L.left
  let _ : IsAffine (A.pull L.left).base := inferInstanceAs (IsAffine W)
  let _ : IsReduced (A.pull L.left).base := inferInstanceAs (IsReduced W)
  let C := A.pull L.left
  let l := A.pullMap L.left
  let r := Jet.across (A := A) (B := B) L
  let D' := drop hr C
  obtain ⟨u,hu,eu⟩ := (stableSystem hr).map l
  obtain ⟨v,hv,ev⟩ := (stableSystem hr).map r
  let R : MarkedChartSpan A.ground B.ground (drop hr A).old (drop hr B).old W :=
    ⟨D'.old.prestable.curve,D'.old.prestable.projection,L.left,L.right,L.comm,u,v,hu,hv,
      D'.old.prestable.marks,D'.old.prestable.section_eq,
      compatible_marks l D' _ eu,compatible_marks r D' _ ev⟩
  have hl : mark hr C ≫ u = L.left ≫ mark hr A := by
    change (C.family.prestable.marks 0 ≫ D'.c) ≫ u = l.baseMap ≫ _
    rw [Category.assoc,show D'.c ≫ u = _ from eu,← Category.assoc]
    rw [show C.family.prestable.marks 0 ≫ l.totalMap = _ from l.marks 0,Category.assoc]
    rfl
  have hr' : mark hr C ≫ v = L.right ≫ mark hr B := by
    change (C.family.prestable.marks 0 ≫ D'.c) ≫ v = r.baseMap ≫ _
    rw [Category.assoc,show D'.c ≫ v = _ from ev,← Category.assoc]
    rw [show C.family.prestable.marks 0 ≫ r.totalMap = _ from r.marks 0,Category.assoc]
    rfl
  have hp : (y ≫ mark hr C) ≫ R.projection = y := by
    rw [Category.assoc,show mark hr C ≫ R.projection = 𝟙 _ from mark_base hr C]
    exact Category.comp_id y
  have he : (y ≫ mark hr C) ≫ R.toLeft = (y ≫ L.left) ≫ mark hr A := by
    rw [Category.assoc,Category.assoc,show mark hr C ≫ R.toLeft = _ from hl]
  have hv' := Moves.transport (B := removed hr B) h R y _ rfl hp he
  have ht : (y ≫ mark hr C) ≫ R.toRight = (y ≫ L.right) ≫ mark hr B := by
    rw [Category.assoc,Category.assoc,show mark hr C ≫ R.toRight = _ from hr']
  rw [ht] at hv'
  exact hv'

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

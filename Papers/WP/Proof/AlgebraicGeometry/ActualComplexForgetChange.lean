import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverPullback

/-! Transport the original finite comparisons through the simultaneous contraction. -/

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

variable {P : Pieces Y d} {Q : Pieces Z e}
    {W : Scheme.{0}} {i j : Index Z} (H : DropSystem g n)

def contract (Q : Pieces Z e) (i : Index Z) :
    (Q.family i).family.prestable.curve ⟶ (old H Q i).family.prestable.curve := by
  let _ := reduced_piece Q i
  exact (H.obj (Q.family i)).c

theorem contract_mark (Q : Pieces Z e) (i : Index Z) (t : Fin n) :
    (Q.family i).family.prestable.marks t.succ ≫ contract H Q i =
      (old H Q i).family.prestable.marks t := by
  let _ := reduced_piece Q i
  exact (H.obj (Q.family i)).marks t

structure Change (Q : Pieces Z e) {i j : Index Z} (L : Q.Span i j W) where
  span : MarkedChartSpan (old H Q i).ground (old H Q j).ground (old H Q i).family
    (old H Q j).family W
  left : span.left = L.left
  right : span.right = L.right
  c : L.curve ⟶ span.curve
  projection : c ≫ span.projection = L.projection
  first : c ≫ span.toLeft = L.toLeft ≫ contract H Q i
  second : c ≫ span.toRight = L.toRight ≫ contract H Q j
  marks : ∀ t : Fin n, L.marks t.succ ≫ c = span.marks t

private def rightArrow {A B : Family g n} [IsLocallyNoetherian W]
    (L : MarkedChartSpan A.ground B.ground A.family B.family W) :
    A.pull L.left ⟶ B where
  baseMap := L.right
  totalMap := L.leftCart.isoPullback.inv ≫ L.toRight
  ground_eq := L.comm.symm
  square := by
    have hi : IsPullback L.leftCart.isoPullback.inv (pullback.snd _ _) L.projection (𝟙 W) :=
      IsPullback.of_horiz_isIso ⟨L.leftCart.isoPullback_inv_snd.trans (Category.comp_id _).symm⟩
    have he := hi.paste_horiz L.rightCart
    rw [Category.id_comp] at he
    exact he
  marks t := by
    have hm : (A.pull L.left).family.prestable.marks t ≫ L.leftCart.isoPullback.inv =
        L.marks t := by
      apply L.leftCart.hom_ext
      · rw [Category.assoc, L.leftCart.isoPullback_inv_fst, L.leftMarks]
        exact (A.pullMap L.left).marks t
      · rw [Category.assoc, L.leftCart.isoPullback_inv_snd, L.section_eq]
        exact (A.pull L.left).family.prestable.section_eq t
    rw [← Category.assoc, hm, L.rightMarks]

set_option maxHeartbeats 1500000 in
-- Keep the two original projections and the map on the actual common curve.
theorem change (L : Q.Span i j W) [IsAffine W] [Etale L.left] :
    Nonempty (Change H Q L) := by
  let _ := reduced_piece Q i
  let _ := reduced_piece Q j
  let _ := actualEtale_isReduced L.left
  let _ := LocallyOfFiniteType.isLocallyNoetherian L.left
  let A := (Q.family i).pull L.left
  let l := (Q.family i).pullMap L.left
  let r := rightArrow (A := Q.family i) (B := Q.family j) L
  let _ : IsAffine ((Q.family i).pull L.left).base := inferInstanceAs (IsAffine W)
  let _ : IsReduced ((Q.family i).pull L.left).base := inferInstanceAs (IsReduced W)
  let D := H.obj A
  obtain ⟨u,hu,eu⟩ := H.map l
  obtain ⟨v,hv,ev⟩ := H.map r
  let B : MarkedChartSpan (old H Q i).ground (old H Q j).ground (old H Q i).family
      (old H Q j).family W :=
    ⟨D.old.prestable.curve, D.old.prestable.projection,L.left,L.right,L.comm,u,v,hu,hv,
      D.old.prestable.marks,D.old.prestable.section_eq,
      compatible_marks l D _ eu,compatible_marks r D _ ev⟩
  refine ⟨⟨B,rfl,rfl,L.leftCart.isoPullback.hom ≫ D.c,?_,?_,?_,?_⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (L.leftCart.isoPullback.hom ≫ ·)
      D.over_base).trans L.leftCart.isoPullback_hom_snd)
  · change (L.leftCart.isoPullback.hom ≫ D.c) ≫ u = _
    rw [Category.assoc,eu,← Category.assoc]
    exact congrArg (· ≫ contract H Q i) L.leftCart.isoPullback_hom_fst
  · change (L.leftCart.isoPullback.hom ≫ D.c) ≫ v = _
    rw [Category.assoc,ev]
    change L.leftCart.isoPullback.hom ≫ (L.leftCart.isoPullback.inv ≫ L.toRight) ≫ _ = _
    rw [Category.assoc,Iso.hom_inv_id_assoc]
    rfl
  intro t
  have he : L.marks t.succ ≫ L.leftCart.isoPullback.hom =
      A.family.prestable.marks t.succ := by
    apply pullback.hom_ext
    · rw [Category.assoc,L.leftCart.isoPullback_hom_fst,L.leftMarks]
      exact (l.marks t.succ).symm
    rw [Category.assoc,L.leftCart.isoPullback_hom_snd,L.section_eq]
    exact (A.family.prestable.section_eq _).symm
  rw [← Category.assoc,he,D.marks]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

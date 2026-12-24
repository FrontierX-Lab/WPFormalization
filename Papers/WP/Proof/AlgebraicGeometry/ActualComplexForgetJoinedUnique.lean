import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetJoined

/-! Uniqueness of the comparison produced by three matching comparison parameters. -/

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

variable {A B D E : Family g n} {V W X T T' N : Scheme.{0}}
    {C : MarkedChartSpan A.ground B.ground A.family B.family W}
    {L : MarkedChartSpan A.ground D.ground A.family D.family V}
    {R : MarkedChartSpan B.ground E.ground B.family E.family X}
    {u : T ⟶ W} {v : T ⟶ V} {w : T ⟶ X}
    {u' : T' ⟶ W} {v' : T' ⟶ V} {w' : T' ⟶ X}
    {J : Joined C L R u v w} {J' : Joined C L R u' v' w'}
    {M : MarkedChartSpan D.ground E.ground D.family E.family N}

set_option maxHeartbeats 1800000 in
-- Compare the actual common curve first against the left leg, then the parent, then the right leg.
theorem Joined.unique (h : M.Universal) {a : T ⟶ N} {b : T' ⟶ N}
    (ha : J.span.Factors M a) (hb : J'.span.Factors M b) {Z : Scheme.{0}}
    (x : Z ⟶ T) (y : Z ⟶ T') (hx : x ≫ u = y ≫ u') (hl : x ≫ v = y ≫ v')
    (hr : x ≫ w = y ≫ w') : x ≫ a = y ≫ b := by
  let I := J.span.reindex x
  let l := pullback.fst J.span.projection x
  have hp : l ≫ J.span.projection = I.projection ≫ x := pullback.condition
  have hL : I.left = y ≫ J'.span.left := by
    change x ≫ J.span.left = _
    rw [J.left,J'.left,← Category.assoc,hl,Category.assoc]
  have hR : I.right = y ≫ J'.span.right := by
    change x ≫ J.span.right = _
    rw [J.right,J'.right,← Category.assoc,hr,Category.assoc]
  have hm : I.toLeft ≫ D.family.prestable.projection =
      (I.projection ≫ y) ≫ J'.span.left := by
    rw [Category.assoc,← hL, I.leftCart.w]
  let r := J'.span.leftCart.lift I.toLeft (I.projection ≫ y) hm
  have he : r ≫ J'.span.projection = I.projection ≫ y := J'.span.leftCart.lift_snd _ _ _
  have hf : r ≫ J'.span.toLeft = l ≫ J.span.toLeft := J'.span.leftCart.lift_fst _ _ _
  have h₁ : r ≫ J'.first = l ≫ J.first := by
    apply L.rightCart.hom_ext
    · rw [Category.assoc, J'.two, hf, Category.assoc, J.two]
    rw [Category.assoc, J'.firstBase,← Category.assoc,he,Category.assoc,
      Category.assoc l, J.firstBase, ← Category.assoc l,hp,Category.assoc,hl]
  have h₂ : r ≫ J'.parent = l ≫ J.parent := by
    apply C.leftCart.hom_ext
    · rw [Category.assoc, ← J'.one, ← Category.assoc,h₁,Category.assoc,J.one,Category.assoc]
    rw [Category.assoc, J'.parentBase,← Category.assoc,he,Category.assoc,
      Category.assoc l, J.parentBase, ← Category.assoc l,hp,Category.assoc,hx]
  have h₃ : r ≫ J'.second = l ≫ J.second := by
    apply R.leftCart.hom_ext
    · rw [Category.assoc,J'.three,← Category.assoc,h₂,Category.assoc,← J.three,Category.assoc]
    rw [Category.assoc, J'.secondBase,← Category.assoc,he,Category.assoc,
      Category.assoc l, J.secondBase, ← Category.assoc l,hp,Category.assoc,hr]
  have ht : r ≫ J'.span.toRight = I.toRight := by
    rw [← J'.four,← Category.assoc,h₃,Category.assoc,J.four]
    rfl
  have hI : I.Factors J.span x := ⟨rfl,rfl,l,hp,rfl,rfl⟩
  have hI' : I.Factors J'.span y := ⟨hL.symm,hR.symm,r,he,hf,ht⟩
  exact (h I).unique (hI.trans ha) (hI'.trans hb)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

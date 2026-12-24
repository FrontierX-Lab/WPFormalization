import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetJoined

/-! The right side of a joined comparison agrees on arbitrary probes of the curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable ComplexEtale ComplexEtale.Forget
local notation:max "pt " R:max => Spec (CommRingCat.of R)
namespace Normal

variable {g n : ℕ} {A B D E : Family g n} {V W X T N : Scheme.{0}}
    {C : MarkedChartSpan A.ground B.ground A.family B.family W}
    {L : MarkedChartSpan A.ground D.ground A.family D.family V}
    {R : MarkedChartSpan B.ground E.ground B.family E.family X}
    {u : T ⟶ W} {v : T ⟶ V} {w : T ⟶ X}
    (J : Joined C L R u v w)
    {M : MarkedChartSpan D.ground E.ground D.family E.family N}
    {a : T ⟶ N}
set_option maxHeartbeats 1000000 in
-- Start with the first target projection and use each Cartesian square once.
theorem joined_right (ha : J.span.Factors M a) {Z : Scheme.{0}}
    (x : Z ⟶ T) (l : Z ⟶ L.curve) (r : Z ⟶ R.curve) (s : Z ⟶ C.curve)
    (m : Z ⟶ M.curve)
    (hl : l ≫ L.projection = x ≫ v) (hr : r ≫ R.projection = x ≫ w)
    (hs : s ≫ C.projection = x ≫ u) (hm : m ≫ M.projection = x ≫ a)
    (h₁ : l ≫ L.toLeft = s ≫ C.toLeft) (h₂ : r ≫ R.toLeft = s ≫ C.toRight)
    (h₃ : l ≫ L.toRight = m ≫ M.toLeft) : r ≫ R.toRight = m ≫ M.toRight := by
  obtain ⟨_,_,b,hb,hb₁,hb₂⟩ := ha
  have he : (l ≫ L.toRight) ≫ D.family.prestable.projection = x ≫ J.span.left := by
    rw [Category.assoc,L.rightCart.w,← Category.assoc,hl,Category.assoc,J.left]
  let z := J.span.leftCart.lift (l ≫ L.toRight) x he
  have hz : z ≫ J.span.projection = x := J.span.leftCart.lift_snd _ _ _
  have ht : z ≫ J.span.toLeft = l ≫ L.toRight := J.span.leftCart.lift_fst _ _ _
  have hL : z ≫ J.first = l := by
    apply L.rightCart.hom_ext
    · rw [Category.assoc,J.two,ht]
    rw [Category.assoc,J.firstBase,← Category.assoc,hz,hl]
  have hC : z ≫ J.parent = s := by
    apply C.leftCart.hom_ext
    · rw [Category.assoc,← J.one,← Category.assoc,hL,h₁]
    rw [Category.assoc,J.parentBase,← Category.assoc,hz,hs]
  have hR : z ≫ J.second = r := by
    apply R.leftCart.hom_ext
    · rw [Category.assoc,J.three,← Category.assoc,hC,h₂]
    rw [Category.assoc,J.secondBase,← Category.assoc,hz,hr]
  have hM : z ≫ b = m := by
    apply M.leftCart.hom_ext
    · rw [Category.assoc,hb₁,ht,h₃]
    rw [Category.assoc,hb,← Category.assoc,hz,hm]
  rw [← hR,← hM,Category.assoc,Category.assoc,hb₂,J.four]

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

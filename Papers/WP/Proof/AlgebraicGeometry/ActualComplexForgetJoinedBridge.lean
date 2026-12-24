import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetJoined

/-! The four sides of the actual comparison square agree on an arbitrary test curve. -/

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

namespace Joined

variable {A B D E : Family g n} {V W X T U N : Scheme.{0}}
    {C : MarkedChartSpan A.ground B.ground A.family B.family W}
    {L : MarkedChartSpan A.ground D.ground A.family D.family V}
    {R : MarkedChartSpan B.ground E.ground B.family E.family X}
    {M : MarkedChartSpan D.ground E.ground D.family E.family N}
    {u : T ⟶ W} {v : T ⟶ V} {w : T ⟶ X}
    (J : Joined C L R u v w)

include J in
theorem angles (i : Fin n) :
    v ≫ L.left = u ≫ C.left ∧ w ≫ R.left = u ≫ C.right := by
  have hπ : Epi J.span.projection := ⟨by
    intro _ a b h
    simpa only [← Category.assoc,J.span.section_eq,Category.id_comp] using
      congrArg (J.span.marks i ≫ ·) h⟩
  constructor
  · apply (cancel_epi J.span.projection).mp
    rw [← Category.assoc,← J.firstBase,Category.assoc,← L.leftCart.w,← Category.assoc,
      J.one,Category.assoc,C.leftCart.w,← Category.assoc,J.parentBase,Category.assoc]
  apply (cancel_epi J.span.projection).mp
  rw [← Category.assoc,← J.secondBase,Category.assoc,← R.leftCart.w,← Category.assoc,
    J.three,Category.assoc,C.rightCart.w,← Category.assoc,J.parentBase,Category.assoc]

set_option maxHeartbeats 1400000 in
-- Lift via the two Cartesian left legs and identify the remaining right leg by uniqueness.
theorem bridge (i : Fin n) {z : T ⟶ N} (hz : J.span.Factors M z)
    (f : U ⟶ C.curve) (π : U ⟶ T) (hf : f ≫ C.projection = π ≫ u) :
    ∃ (l : U ⟶ L.curve) (p : U ⟶ R.curve) (t : U ⟶ M.curve),
      l ≫ L.projection = π ≫ v ∧ p ≫ R.projection = π ≫ w ∧ t ≫ M.projection = π ≫ z ∧
      l ≫ L.toLeft = f ≫ C.toLeft ∧ p ≫ R.toLeft = f ≫ C.toRight ∧
      t ≫ M.toLeft = l ≫ L.toRight ∧ t ≫ M.toRight = p ≫ R.toRight := by
  obtain ⟨_,_,a,ha,hl,hr⟩ := hz
  have hc : (f ≫ C.toLeft) ≫ A.family.prestable.projection = (π ≫ v) ≫ L.left := by
    rw [Category.assoc,C.leftCart.w,← Category.assoc,hf,Category.assoc,
      Category.assoc π,(J.angles i).1]
  let l := L.leftCart.lift _ _ hc
  have h₁ : l ≫ L.toLeft = f ≫ C.toLeft := L.leftCart.lift_fst _ _ _
  have h₂ : l ≫ L.projection = π ≫ v := L.leftCart.lift_snd _ _ _
  have hd : (l ≫ L.toRight) ≫ D.family.prestable.projection = π ≫ J.span.left := by
    rw [Category.assoc,L.rightCart.w,← Category.assoc,h₂,Category.assoc,J.left]
  let b := J.span.leftCart.lift _ _ hd
  have h₃ : b ≫ J.span.toLeft = l ≫ L.toRight := J.span.leftCart.lift_fst _ _ _
  have h₄ : b ≫ J.span.projection = π := J.span.leftCart.lift_snd _ _ _
  have h₅ : b ≫ J.first = l := by
    apply L.rightCart.hom_ext
    · rw [Category.assoc,J.two,h₃]
    rw [Category.assoc,J.firstBase,← Category.assoc,h₄,h₂]
  have h₆ : b ≫ J.parent = f := by
    apply C.leftCart.hom_ext
    · rw [Category.assoc,← J.one,← Category.assoc,h₅,h₁]
    rw [Category.assoc,J.parentBase,← Category.assoc,h₄,hf]
  refine ⟨l,b ≫ J.second,b ≫ a,h₂,?_,?_,h₁,?_,?_,?_⟩
  · rw [Category.assoc,J.secondBase,← Category.assoc,h₄]
  · rw [Category.assoc,ha,← Category.assoc,h₄]
  · rw [Category.assoc,J.three,← Category.assoc,h₆]
  · rw [Category.assoc,hl,h₃]
  rw [Category.assoc,hr,Category.assoc,J.four]

end Joined


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

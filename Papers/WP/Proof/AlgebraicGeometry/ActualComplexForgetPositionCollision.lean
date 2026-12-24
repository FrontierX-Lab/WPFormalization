import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionMark

/-! The contraction of the collision family moves in the constant curve to first order. -/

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

def Test (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily k g n)
    (p : k ⟶ F.prestable.curve) : Prop :=
  ∃ B : Lift hr F, B.point = p ∧ ∃ y : D ⟶ B.A.base, red ≫ y = B.x ∧
    MovingMark hr B.A F y

end Position

namespace Moving

open SepTree

theorem moving_tail (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily k g n)
    [Smooth F.prestable.projection] (t : Fin n) :
    Position.Test hr F (mark F t) := by
  let _ := integral F
  let _ := noetherian F
  let _ := valuation F t
  let _ : Algebra ℂ (R F t) := (Spec.preimage (q F t)).hom.toAlgebra
  let _ := (E F t).prestable.proper
  obtain ⟨L⟩ := Collision.make (R := R F t) (E F t) t (a F t)
    (section_eq F t) (distinct F t) (collision F t)
  let G := Trait.modified (R := R F t) L (collision F t)
  let A : Family g (n + 1) := ⟨V F t,inferInstance,q F t,G⟩
  let _ : IsAffine A.base := inferInstanceAs (IsAffine (V F t))
  let _ : IsReduced A.base := inferInstanceAs (IsReduced (V F t))
  let D := drop hr A
  obtain ⟨b,hb⟩ := Trait.comparison (R := R F t) L (collision F t) hr (q F t) D
  let f : cartesianStableFamily D.old (x F t) ⟶ F :=
    (cartesianStableFamilyFunctor (x F t)).map b ≫
    (stage F (q F t) (x F t) (𝟙 _) (base F t)).hom ≫
    (cartesianStableFamilyIdentity.app F).hom
  let B : Lift hr F := ⟨A,inferInstance,inferInstance,x F t,base F t,f⟩
  obtain ⟨v,hv,hb',hn⟩ := Jet.direction F t
  obtain ⟨y,hy,hv'⟩ := Jet.stalk v (mark F t) hv
  have he : y ≫ q F t = Jet.base := by rw [q,← Category.assoc,hv',hb']
  refine ⟨B,(B.point_eq_iff t).mpr ?_,y,hy,Position.motion hr A b y he ?_⟩
  · change x F t ≫ G.prestable.marks 0 ≫ D.c = x F t ≫ D.old.prestable.marks t
    apply (cancel_mono b.iso.hom).mp
    rw [Category.assoc,Category.assoc,hb,Category.assoc (x F t),b.marks,
      show G.prestable.marks 0 = _ from Trait.fresh (R := R F t) L
        (collision F t),L.last]
    exact coincide F t
  have hm : y ≫ Position.mark hr A ≫ b.iso.hom ≫ pullback.fst F.prestable.projection A.ground =
      v := by
    change y ≫ (G.prestable.marks 0 ≫ D.c) ≫ b.iso.hom ≫
      pullback.fst F.prestable.projection (q F t) = _
    rw [Category.assoc,← Category.assoc D.c,hb,
      show G.prestable.marks 0 = _ from Trait.fresh (R := R F t) L (collision F t),
      ← Category.assoc (L.w _),L.last]
    rw [show a F t ≫ _ = m F t from pullback.lift_fst _ _ _,hv']
  dsimp only
  rw [hm,hv]
  exact hn

end Moving


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

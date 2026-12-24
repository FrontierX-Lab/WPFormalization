import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMovingTangent

/-! An actual transverse first-order deformation with constant contracted family. -/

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

namespace Jet

open PencilSlice

structure Test (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily k g n) (t : Fin n) where
  B : Lift hr F
  mark : B.point = F.prestable.marks t
  y : D ⟶ B.A.base
  center : red ≫ y = B.x
  scalar : y ≫ B.A.ground = base
  active : ¬ Vertical.Vanishes y ((drop hr B.A).marks t)
  fixed : cartesianStableFamily (drop hr B.A).old y ⟶ cartesianStableFamily F base

end Jet

namespace Moving

open SepTree

theorem first_order (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily k g n)
    [Smooth F.prestable.projection] (t : Fin n) :
    Nonempty (Jet.Test hr F t) := by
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
  obtain ⟨y,hy,he,hn⟩ := Jet.moving F t
  have hact : ¬ Vertical.Vanishes y (D.marks t) := fun h =>
    hn (Vertical.modification (R := R F t) L (collision F t) D b hb y h)
  let j := (cartesianStableFamilyFunctor y).map b ≫
    (stage F (q F t) y Jet.base he).hom
  refine ⟨⟨B,(B.point_eq_iff t).mpr ?_,y,hy,he,hact,j⟩⟩
  change x F t ≫ G.prestable.marks 0 ≫ D.c = x F t ≫ D.old.prestable.marks t
  apply (cancel_mono b.iso.hom).mp
  rw [Category.assoc,Category.assoc,hb,Category.assoc (x F t),b.marks,
    show G.prestable.marks 0 = _ from Trait.fresh (R := R F t) L
      (collision F t),L.last]
  exact coincide F t

end Moving


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

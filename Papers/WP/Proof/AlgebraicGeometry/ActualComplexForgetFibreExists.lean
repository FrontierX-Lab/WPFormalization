import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreMoving
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreModified
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreOrdinaryPoint

/-! Every point of a smooth fixed curve occurs in the forgetful fibre, including old marks. -/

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

namespace Moving

open SepTree

theorem tail (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily k g n)
    [Smooth F.prestable.projection] (t : Fin n) :
    ∃ B : Lift hr F, B.point = F.prestable.marks t := by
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
  refine ⟨B,(B.point_eq_iff t).mpr ?_⟩
  change x F t ≫ G.prestable.marks 0 ≫ D.c = x F t ≫ D.old.prestable.marks t
  apply (cancel_mono b.iso.hom).mp
  rw [Category.assoc,Category.assoc,hb,Category.assoc (x F t),b.marks,
    show G.prestable.marks 0 = _ from Trait.fresh (R := R F t) L
      (collision F t),L.last]
  exact coincide F t

end Moving

theorem exists_lift (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily k g n)
    [Smooth F.prestable.projection] (a : k ⟶ F.prestable.curve)
    (ha : a ≫ F.prestable.projection = 𝟙 _) :
    ∃ B : Lift hr F, B.point = a := by
  by_cases h : ∃ t, a = F.prestable.marks t
  · obtain ⟨t,rfl⟩ := h
    exact Moving.tail hr F t
  exact Fresh.lift hr (Fresh.ofPoint F a ha (not_exists.mp h))


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

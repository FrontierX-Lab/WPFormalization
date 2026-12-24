import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreTail

/-! Uniqueness of the lift over each retained mark, after fixing the old curve. -/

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

namespace Lift

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

theorem collision_unique {B' : Lift hr F} (t : Fin n)
    (ht : B.point = F.prestable.marks t) (ht' : B'.point = F.prestable.marks t) :
    ∃! a : B.source ⟶ B'.source, a.iso.hom ≫ B'.contract = B.contract := by
  obtain ⟨I,hi,hj⟩ := B.collision t ht
  obtain ⟨J,hi',hj'⟩ := B'.collision t ht'
  obtain ⟨a,hai,haj⟩ := I.iso J
  refine ⟨a,?_,?_⟩
  · apply (pushout_of_cover I.meet I.cover).hom_ext
    · rw [← Category.assoc,hai,hi,hi']
    rw [← Category.assoc,haj,hj,hj']
  intro b hb
  have hu := Split.unique B'.A.family B'.x (𝟙 k) I J B'.contract hi'
    (fun i h => B'.unique_section t ht' J.i i hi' h)
  exact hu.unique (by rw [hb,hi])
    (by rw [← Category.assoc,hai,hi'])

end Lift

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

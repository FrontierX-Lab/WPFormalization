import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckOnlyMark

/-! A unique geometric node lies above a colliding retained mark. -/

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

namespace Projection

open Fibre Tail


open WP.Geometry.ComponentStability SepTree.Cutting

attribute [local instance] PointedPrestableFamily.lfp
local notation "o" => IsLocalRing.closedPoint ℂ

theorem node_in_fibre {S : Scheme.{0}} (F : StableMarkedCurveFamily S g n)
    (x : Point S) (y : Point F.prestable.curve)
    (hy : y o ∉ F.prestable.projection.smoothLocus) (he : y ≫ F.prestable.projection = x) :
    ∃ z : Point (pullback F.prestable.projection x),
      z ≫ pullback.snd F.prestable.projection x = 𝟙 _ ∧
      z ≫ pullback.fst F.prestable.projection x = y ∧
      ¬ SmoothAt (pullback.snd F.prestable.projection x) (z o) := by
  subst x
  exact ⟨_,pullback.lift_snd _ _ _,pullback.lift_fst _ _ _,
    PencilSlice.nonsmooth_fibre_mark F y hy⟩

theorem singular_image_injective {hr : 2 < 2 * g + n} {C : StableMarkedCurveFamily k g n}
    (B : Lift hr C) (t : Fin n) (ht : B.point = C.prestable.marks t)
    (z w : Point B.A.family.prestable.curve)
    (hz : z o ∉ B.A.family.prestable.projection.smoothLocus)
    (hw : w o ∉ B.A.family.prestable.projection.smoothLocus)
    (hz' : z ≫ B.A.family.prestable.projection = B.x)
    (hw' : w ≫ B.A.family.prestable.projection = B.x)
    (h : z ≫ (drop hr B.A).c = w ≫ (drop hr B.A).c) : z = w := by
  obtain ⟨a,ha,ha',hna⟩ := node_in_fibre B.A.family B.x z hz hz'
  obtain ⟨b,hb,hb',hnb⟩ := node_in_fibre B.A.family B.x w hw hw'
  have he : a ≫ B.c = b ≫ B.c := by
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc,Lift.c,fibreMap_fst,← Category.assoc,ha',
        ← Category.assoc b,hb',h]
    rw [Category.assoc,Category.assoc,Lift.c,fibreMap_snd,ha,hb]
  have ht' := contracted_node_unique B t ht a b hna hnb
    (by rw [Lift.contract,← Category.assoc,← Category.assoc,he])
  have he' : a = b := congrArg Subtype.val
    ((pointEquivClosedPoint B.source.prestable.projection).injective
      (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) (Subtype.ext ht'))
  rw [← ha',← hb',he']

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

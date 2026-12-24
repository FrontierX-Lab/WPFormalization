import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreUnchanged
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreTailUnique

/-! The point of the old curve classifies lifts with no residual automorphism. -/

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

theorem free_unique {B' : Lift hr F} (he : B.point = B'.point)
    (h : IsIso B.contract) (h' : IsIso B'.contract) :
    ∃! a : B.source ⟶ B'.source, a.iso.hom ≫ B'.contract = B.contract := by
  let u := asIso B.contract ≪≫ (asIso B'.contract).symm
  have hu : u.hom ≫ B'.contract = B.contract := by simp [u]
  have hv : u.hom ≫ B'.source.prestable.projection = B.source.prestable.projection := by
    rw [← B'.over_base, ← Category.assoc,hu,B.over_base]
  have hm : ∀ i, B.source.prestable.marks i ≫ u.hom = B'.source.prestable.marks i := by
    intro i
    apply (cancel_mono B'.contract).mp
    rw [Category.assoc,hu]
    cases i using Fin.cases with
    | zero => exact he
    | succ t => exact (B.marks t).trans (B'.marks t).symm
  refine ⟨⟨u,hv,hm⟩,hu,?_⟩
  intro a ha
  exact MarkedFamilyIso.ext_iso (Iso.ext ((cancel_mono B'.contract).mp (ha.trans hu.symm)))

theorem unique [Smooth F.prestable.projection] (B' : Lift hr F) (he : B.point = B'.point) :
    ∃! a : B.source ⟶ B'.source, a.iso.hom ≫ B'.contract = B.contract := by
  by_cases h : ∃ t, B.point = F.prestable.marks t
  · obtain ⟨t,ht⟩ := h
    exact B.collision_unique t ht (he.symm.trans ht)
  push Not at h
  exact B.free_unique he (B.unchanged h) (B'.unchanged (he ▸ h))

theorem point_iff [Smooth F.prestable.projection] (B' : Lift hr F) :
    B.point = B'.point ↔ ∃! a : B.source ⟶ B'.source,
      a.iso.hom ≫ B'.contract = B.contract := by
  refine ⟨B.unique B',fun h => ?_⟩
  obtain ⟨a,ha,_⟩ := h
  exact B.point_eq (B' := B') (a := a) ha

theorem aut [Smooth F.prestable.projection] (a : B.source ⟶ B.source)
    (ha : a.iso.hom ≫ B.contract = B.contract) : a = 𝟙 _ :=
  (B.unique B rfl).unique ha (Category.id_comp _)

end Lift

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

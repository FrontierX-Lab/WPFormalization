import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskWeights

/-! Transport fibre disks and their lifts through an isomorphism of marked curves. -/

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

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}



variable {C' : StableMarkedCurveFamily k g n} (α : C ⟶ C')


def System.along (S : System F C) : System F C' where
  size := S.size
  patch i := (S.patch i).along α
  covers x := by
    have hi : α.iso.inv ≫ C.prestable.projection = C'.prestable.projection := by
      exact (congrArg (α.iso.inv ≫ ·) α.hom_over.symm).trans (α.iso.inv_hom_id_assoc _)
    obtain ⟨i,z,hz,he⟩ := S.covers ⟨x.val ≫ α.iso.inv,by
      rw [Category.assoc,hi,x.property]⟩
    refine ⟨i,z,hz,?_⟩
    change ((S.patch i).disk.along α).point z = _
    rw [Disk.along_point,he]
    change (x.val ≫ α.iso.inv) ≫ α.iso.hom = x.val
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  distinct := by
    intro i j h
    change ((S.patch i).disk.along α).point 0 = ((S.patch j).disk.along α).point 0 at h
    rw [Disk.along_point, Disk.along_point,cancel_mono] at h
    exact S.distinct h

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

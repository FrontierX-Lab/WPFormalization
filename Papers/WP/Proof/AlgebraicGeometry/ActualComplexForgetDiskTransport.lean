import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreSystem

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


def Disk.along (D : Disk C.prestable.projection) : Disk C'.prestable.projection where
  U := D.U
  affine := D.affine
  j := D.j ≫ α.iso.hom
  immersion := by infer_instance
  A := { D.A with base := by rw [D.A.base, Category.assoc, α.hom_over] }
  c := D.c
  r := D.r
  pos := D.pos
  inside := D.inside

theorem Disk.along_point (D : Disk C.prestable.projection) (z : ℂ) :
    (D.along α).point z = D.point z ≫ α.iso.hom :=
  (Category.assoc _ _ _).symm

def Patch.along (D : Patch F C) : Patch F C' where
  disk := D.disk.along α
  i := D.i
  x := D.x
  u := D.u ≫ α
  a := D.a
  b := D.b
  smooth := D.smooth
  lands := D.lands
  analytic := D.analytic
  inverse := D.inverse
  projects := D.projects
  position t ht := by
    rw [Disk.along_point, ← D.position t ht]
    change _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _ ≫ _ ≫ _) ≫ _
    simp only [Category.assoc]
    rfl
  isolated t ht s hs := D.isolated t ht s (by
    apply (cancel_mono α.iso.hom).mp
    rw [← Disk.along_point,hs,α.marks])
  read := D.read
  covers := D.covers

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

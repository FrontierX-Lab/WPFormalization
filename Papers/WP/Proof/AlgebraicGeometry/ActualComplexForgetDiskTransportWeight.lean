import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskSystemTransport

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


theorem Disk.along_cutoff (D : Disk C.prestable.projection) (s : Point C.prestable.curve) :
    (D.along α).cutoff (s ≫ α.iso.hom) = D.cutoff s := by
  by_cases h : D.inner s
  · obtain ⟨t,ht,rfl⟩ := h
    rw [← D.along_point α, (D.along α).cutoff_point ht,D.cutoff_point ht]
    rfl
  have h' : ¬ (D.along α).inner (s ≫ α.iso.hom) := by
    rintro ⟨t,ht,he⟩
    rw [D.along_point α, cancel_mono] at he
    exact h ⟨t,ht,he⟩
  simp only [Disk.cutoff,dite_eq_right h,dite_eq_right h']

theorem System.along_weight (S : System F C) (i l : Fin S.size) (z : ℂ) :
    (S.along α).weight i l z = S.weight i l z := by
  have hu (r : Fin S.size) :
      ((S.along α).disk r).cutoff (((S.along α).disk i).point z) =
        (S.disk r).cutoff ((S.disk i).point z) := by
    change ((S.disk r).along α).cutoff (((S.disk i).along α).point z) = _
    rw [Disk.along_point,Disk.along_cutoff]
  simp only [System.weight,System.total,hu]
  rfl

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

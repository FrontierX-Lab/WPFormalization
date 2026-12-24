import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreProjection

/-! Reindexing at a specified source arrow fixes the target identification uniquely. -/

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

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)
    {C : StableMarkedCurveFamily k g n}


theorem lift_epi [Smooth C.prestable.projection] (B : Lift hr C) : Epi B.contract := by
  by_cases h : ∃ t, B.point = C.prestable.marks t
  · obtain ⟨t,ht⟩ := h
    obtain ⟨I,hi,_⟩ := B.collision t ht
    have h' : Epi (I.i ≫ B.contract) := hi.symm ▸ inferInstanceAs (Epi (𝟙 C.prestable.curve))
    exact epi_of_epi I.i B.contract
  push Not at h
  let _ := B.unchanged h
  infer_instance

theorem fixed_unique [Smooth C.prestable.projection] (i : Index Z)
    {x : Model e} (hx : x ∈ (Q i).coordinates.domain)
    (u v : P.curve (F.onIndex i) (F.onChart i x) ⟶ C)
    (h : (F.fixed i hx u).contract = (F.fixed i hx v).contract) : u = v := by
  let B := F.fixed i hx u
  let _ := lift_epi B
  let _ : Epi B.c := by
    have : B.c = B.contract ≫ B.toOld.iso.inv := by
      rw [Lift.contract,Category.assoc,Iso.hom_inv_id,Category.comp_id]
    rw [this]
    infer_instance
  apply (cancel_epi (F.contracted i hx)).mp
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  exact (cancel_epi B.c).mp h

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

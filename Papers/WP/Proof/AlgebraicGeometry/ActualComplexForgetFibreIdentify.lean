import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreRebase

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

namespace Fibre.Lift

open Tail SepTree.Cutting

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

theorem reindex_contract (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (x : Point A.base) (hx : x ≫ A.ground = 𝟙 _)
    (a : cartesianStableFamily A.family x ⟶ B.source) :
    ∃ t : cartesianStableFamily (drop hr A).old x ⟶ F,
      a.iso.hom ≫ B.contract = (Lift.mk A ‹_› ‹_› x hx t : Lift hr F).contract := by
  let G := cartesianStableFamily A.family x
  obtain ⟨u,hu⟩ := transport hr A x hx (𝟙 G)
  obtain ⟨v,hv⟩ := transport hr B.A B.x B.base a
  let t : cartesianStableFamily (drop hr A).old x ⟶ F := u.symm ≫ v ≫ B.toOld
  refine ⟨t,?_⟩
  let D := drop hr (constant G)
  let r := fibreMap x (drop hr A).c (drop hr A).over_base
  change D.c ≫ u.iso.hom = 𝟙 _ ≫ r at hu
  rw [Category.id_comp] at hu
  change a.iso.hom ≫ B.c ≫ B.toOld.iso.hom =
    r ≫ u.iso.inv ≫ v.iso.hom ≫ B.toOld.iso.hom
  rw [← Category.assoc,← hv,← hu,Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]

end Fibre.Lift

namespace Projection

open Fibre Tail

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)
    {C : StableMarkedCurveFamily k g n}


theorem identify [Smooth C.prestable.projection] (B : Lift hr C) (i : Index Z)
    {x : Model e} (hx : x ∈ (Q i).coordinates.domain)
    (a : B.source ⟶ Q.curve i x) :
    ∃! u : P.curve (F.onIndex i) (F.onChart i x) ⟶ C,
      a.iso.hom ≫ (F.fixed i hx u).contract = B.contract := by
  let _ := reduced_piece Q i
  obtain ⟨t,ht⟩ := B.reindex_contract (Q.family i) ((Q i).coordinates.point x)
    ((Q i).coordinates.ground_eq hx) a.symm
  let u : P.curve (F.onIndex i) (F.onChart i x) ⟶ C := (F.contracted i hx).symm ≫ t
  have he : F.contracted i hx ≫ u = t := by
    change _ ≫ Groupoid.inv _ ≫ _ = _
    simp
  have h : a.iso.hom ≫ (F.fixed i hx u).contract = B.contract := by
    unfold fixed
    rw [he,← ht]
    exact a.iso.hom_inv_id_assoc _
  refine ⟨u,h,fun v hv => F.fixed_unique i hx v u ?_⟩
  exact (cancel_epi a.iso.hom).mp (hv.trans h.symm)

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

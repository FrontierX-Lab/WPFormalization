import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeleteDisk

/-! Double deletion on smooth curves and the exchange of the two deleted labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}


def deletes (D : StableMarkedCurveFamily K g (n + 1))
    (C : StableMarkedCurveFamily K g n) : Prop :=
  ∃ a : D.prestable.curve ≅ C.prestable.curve,
    a.hom ≫ C.prestable.projection = D.prestable.projection ∧
    ∀ i, D.prestable.marks i.succ ≫ a.hom = C.prestable.marks i

def deletesTwo (D : StableMarkedCurveFamily K g (n + 2))
    (C : StableMarkedCurveFamily K g n) : Prop :=
  ∃ a : D.prestable.curve ≅ C.prestable.curve,
    a.hom ≫ C.prestable.projection = D.prestable.projection ∧
    ∀ i, D.prestable.marks i.succ.succ ≫ a.hom = C.prestable.marks i

theorem smooth_of_iso {m : ℕ} {D : StableMarkedCurveFamily K g m}
    {C : StableMarkedCurveFamily K g n} (hs : Smooth D.prestable.projection)
    (a : D.prestable.curve ≅ C.prestable.curve)
    (ha : a.hom ≫ C.prestable.projection = D.prestable.projection) :
    Smooth C.prestable.projection := by
  have he : a.inv ≫ D.prestable.projection = C.prestable.projection := by
    rw [← ha, Iso.inv_hom_id_assoc]
  rw [← he]
  infer_instance

theorem deletes.compose {D : StableMarkedCurveFamily K g (n + 2)}
    {C B : StableMarkedCurveFamily K g (n + 1)} {A : StableMarkedCurveFamily K g n}
    (h : deletes D C) (e : C ⟶ B) (h' : deletes B A) : deletesTwo D A := by
  obtain ⟨a,ha,ma⟩ := h
  obtain ⟨b,hb,mb⟩ := h'
  refine ⟨a ≪≫ e.iso ≪≫ b, ?_, fun i => ?_⟩
  · simp only [Iso.trans_hom, Category.assoc, hb, e.hom_over, ha]
  simp only [Iso.trans_hom, ← Category.assoc, ma, e.marks, mb]

theorem deletesTwo.exchange {D D' : StableMarkedCurveFamily K g (n + 2)}
    {A B : StableMarkedCurveFamily K g n} (h : deletesTwo D A) (h' : deletesTwo D' B)
    (e : D ⟶ relabelStableFamily D' (swapFresh n)) : Nonempty (A ⟶ B) := by
  obtain ⟨a,ha,ma⟩ := h
  obtain ⟨b,hb,mb⟩ := h'
  let f : D.prestable.curve ≅ D'.prestable.curve := e.iso
  have hf : f.hom ≫ D'.prestable.projection = D.prestable.projection := e.hom_over
  refine ⟨⟨a.symm ≪≫ f ≪≫ b, ?_, fun i => ?_⟩⟩
  · simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,hb,hf,← ha,Iso.inv_hom_id_assoc]
  have hm : D.prestable.marks i.succ.succ ≫ f.hom =
      D'.prestable.marks (swapFresh n i.succ.succ) := e.marks _
  have hu : swapFresh n i.succ.succ = i.succ.succ :=
    Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))
  rw [hu] at hm
  simp only [Iso.trans_hom,Iso.symm_hom,← ma,Category.assoc,Iso.hom_inv_id_assoc]
  rw [← Category.assoc,hm,mb]

variable {d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {hr : 2 < 2 * g + n}

theorem deletes_at (F : Projection (stableSystem hr) Q P) {i : Index Z}
    {x : RealModel e} (hx : complexify e x ∈ (Q i).coordinates.domain)
    (hs : Smooth (Q.curve i (complexify e x)).prestable.projection) :
    deletes (Q.curve i (complexify e x)) (P.curve (F.onIndex i)
      (complexify d (F.chartMap i x))) := by
  rw [Projection.chartMap,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  let B := F.fixed i hx (𝟙 _)
  let _ : Smooth B.source.prestable.projection := hs
  let _ := Surface.Deletion.contract_iso hr B
  exact ⟨asIso B.contract, B.over_base, B.marks⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

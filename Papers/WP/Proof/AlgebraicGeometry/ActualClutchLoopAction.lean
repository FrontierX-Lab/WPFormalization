import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopExchange

/-! Composition acts on the two points of the normalization over the node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch
variable {C D E : StableMarkedCurveFamily (pt K) g (n + 2)}
variable (P : Pair C) (Q : Pair D) (R : Pair E)
variable [IsAlgClosed K]
local notation "X₀" => C.prestable.curve
local notation "a₀" => C.prestable.marks 0 o
local notation "b₀" => C.prestable.marks 1 o

def thenFix (u v : Fix P) : Fix P := by
  refine ⟨u.val ≫ v.val,?_⟩
  change v.val.iso.hom (u.val.iso.hom P.origin) = P.origin
  exact (congrArg v.val.iso.hom u.property).trans v.property

def undo (u : Fix P) : Fix P := by
  refine ⟨u.val.symm,?_⟩
  change u.val.iso.inv P.origin = P.origin
  refine (congrArg u.val.iso.inv u.property.symm).trans ?_
  rw [← Scheme.Hom.comp_apply,u.val.iso.hom_inv_id]
  rfl

def translate (u : Fix P) : Fix P ≃ Fix P where
  toFun v := thenFix P v u
  invFun v := thenFix P v (undo P u)
  left_inv v := by
    apply Subtype.ext
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    change (v.val.iso.hom ≫ u.val.iso.hom) ≫ u.val.iso.inv = _
    rw [Category.assoc,u.val.iso.hom_inv_id,Category.comp_id]
  right_inv v := by
    apply Subtype.ext
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    change (v.val.iso.hom ≫ u.val.iso.inv) ≫ u.val.iso.hom = _
    rw [Category.assoc,u.val.iso.inv_hom_id,Category.comp_id]

theorem translate_source (u v : Fix P) :
    source P (translate P u v) = source P v ≪≫ source P u := by
  let w := translate P u v
  refine (unpin P P w.val w.property).unique (source_eq P w) ?_
  change ((source P v).hom ≫ (source P u).hom) ≫ P.m =
    P.m ≫ v.val.iso.hom ≫ u.val.iso.hom
  rw [Category.assoc,source_eq,← Category.assoc,source_eq,Category.assoc]

theorem toggle (u : Fix P) (hu : ¬ ordered P P u.val) (v : Fix P) :
    ordered P P (translate P u v).val ↔ ¬ ordered P P v.val := by
  have h := (dichotomy P u).resolve_left fun e => hu ((ordered_iff P u).mpr e.1)
  rw [ordered_iff,ordered_iff,translate_source,Iso.trans_hom,Scheme.Hom.comp_apply]
  rcases dichotomy P v with hv|hv
  · rw [hv.1,h.1]
    exact iff_of_false (distinct (C := C)).symm (not_not.mpr rfl)
  rw [hv.1,h.2]
  exact iff_of_true rfl (distinct (C := C)).symm

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

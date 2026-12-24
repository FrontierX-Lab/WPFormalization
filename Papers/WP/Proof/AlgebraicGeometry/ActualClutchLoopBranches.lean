import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopFunctor

/-! Isomorphisms of the glued curves preserving the ordered branches are precisely source arrows. -/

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

abbrev Arrows := family C P ⟶ family D Q

def ordered (v : Arrows P Q) : Prop :=
  v.iso.hom P.origin = Q.origin ∧
  ∀ w : C.prestable.curve ≅ D.prestable.curve, w.hom ≫ Q.m = P.m ≫ v.iso.hom →
    ∀ i : Fin (n + 2), i.val < 2 → w.hom (C.prestable.marks i o) = D.prestable.marks i o

theorem mark_node (u : C ⟶ D) : (act P Q u).iso.hom P.origin = Q.origin := by
  change induced P Q u P.origin = Q.origin
  rw [← P.first,← Scheme.Hom.comp_apply,induced_eq,Scheme.Hom.comp_apply,
    ← Scheme.Hom.comp_apply (C.prestable.marks 0),u.marks,Q.first]

variable [IsAlgClosed K]

theorem unpin (v : Arrows P Q) (hv : v.iso.hom P.origin = Q.origin) :
    ∃! w : C.prestable.curve ≅ D.prestable.curve, w.hom ≫ Q.m = P.m ≫ v.iso.hom :=
  P.iso_lift Q (BoundedPole.field_fibre C) (C.prestable.section_eq 0)
    (C.prestable.section_eq 1) (BoundedPole.field_fibre D)
    (D.prestable.section_eq 0) (D.prestable.section_eq 1) v.iso hv

theorem act_ordered (u : C ⟶ D) : ordered P Q (act P Q u) := by
  refine ⟨mark_node P Q u,?_⟩
  intro w hw i _
  have he := (unpin P Q _ (mark_node P Q u)).unique hw (act_eq P Q u).symm
  rw [he,← Scheme.Hom.comp_apply,u.marks]

theorem act_injective : Function.Injective (act P Q) := by
  intro u v h
  apply MarkedFamilyIso.ext_iso
  exact (unpin P Q _ (mark_node P Q u)).unique (act_eq P Q u).symm
    (h.symm ▸ (act_eq P Q v).symm)

omit [IsAlgClosed K] in
theorem retained_mark (v : Arrows P Q)
    {w : C.prestable.curve ≅ D.prestable.curve} (hw : w.hom ≫ Q.m = P.m ≫ v.iso.hom)
    (i : Fin n) : C.prestable.marks i.succ.succ ≫ w.hom = D.prestable.marks i.succ.succ := by
  symm
  apply Q.same_off
  · rw [Category.assoc,hw,← Category.assoc]
    exact (v.marks i).symm
  intro x
  rw [Scheme.Hom.comp_apply,Subsingleton.elim x o]
  apply (Q.mem_off _).mp
  change D.prestable.marks i.succ.succ o ∈ Q.m ⁻¹ᵁ Q.w.opensRange
  rw [Q.local_preimage]
  exact survives D Q i

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

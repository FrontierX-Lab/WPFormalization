import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopCoequalizer

/-! Pinching acts functorially on the actual groupoids of stable pointed curves. -/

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
abbrev Pair (C : StableMarkedCurveFamily (pt K) g (n + 2)) :=
  Pinch C.prestable.projection (C.prestable.marks 0) (C.prestable.marks 1)

variable (P : Pair C) (Q : Pair D) (R : Pair E)

theorem reduced : IsReduced P.Y := by
  let _ := C.prestable.proper
  let _ := P.proper
  exact atWorstNodal_isReduced _ (P.nodal (BoundedPole.field_fibre C).nodal)

theorem induced_ex (u : C ⟶ D) : ∃ m : P.Y ⟶ Q.Y, P.m ≫ m = u.iso.hom ≫ Q.m := by
  let _ := reduced P
  exact (P.existsUnique_desc (u.iso.hom ≫ Q.m) (by
    rw [← Category.assoc,← Category.assoc,u.marks,u.marks,Q.identify_first,Q.identify_second]
    )).exists

def induced (u : C ⟶ D) : P.Y ⟶ Q.Y := (induced_ex P Q u).choose

theorem induced_eq (u : C ⟶ D) : P.m ≫ induced P Q u = u.iso.hom ≫ Q.m :=
  (induced_ex P Q u).choose_spec

theorem induced_inv (u : C ⟶ D) : induced P Q u ≫ induced Q P u.symm = 𝟙 _ := by
  let _ := reduced P
  let _ := P.epi
  apply (cancel_epi P.m).mp
  rw [← Category.assoc,induced_eq,Category.assoc,induced_eq,Category.comp_id]
  exact u.iso.hom_inv_id_assoc _

def act (u : C ⟶ D) : family C P ⟶ family D Q where
  iso := ⟨induced P Q u,induced Q P u.symm,induced_inv P Q u,induced_inv Q P u.symm⟩
  hom_over := by
    let _ := reduced P
    let _ := P.epi
    change induced P Q u ≫ Q.d = P.d
    apply (cancel_epi P.m).mp
    rw [← Category.assoc,induced_eq,Category.assoc,Q.over_base,P.over_base,u.hom_over]
  marks i := by
    change (C.prestable.marks i.succ.succ ≫ P.m) ≫ induced P Q u =
      D.prestable.marks i.succ.succ ≫ Q.m
    rw [Category.assoc,induced_eq,← Category.assoc,u.marks]

theorem act_eq (u : C ⟶ D) : P.m ≫ (act P Q u).iso.hom = u.iso.hom ≫ Q.m :=
  induced_eq P Q u

theorem act_comp (u : C ⟶ D) (v : D ⟶ E) :
    act P R (u ≫ v) = act P Q u ≫ act Q R v := by
  let _ := reduced P
  let _ := P.epi
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change induced P R (u ≫ v) = induced P Q u ≫ induced Q R v
  apply (cancel_epi P.m).mp
  rw [induced_eq,← Category.assoc,induced_eq,Category.assoc,induced_eq]
  exact Category.assoc _ _ _

theorem act_id : act P P (𝟙 C) = 𝟙 _ := by
  let _ := reduced P
  let _ := P.epi
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change induced P P (𝟙 C) = 𝟙 P.Y
  apply (cancel_epi P.m).mp
  rw [induced_eq,Category.comp_id]
  exact Category.id_comp _

end Pinch

def functor (K : Type) [Field K] [IsAlgClosed K] (g n : ℕ) :
    StableMarkedCurveFamily (pt K) g (n + 2) ⥤
      StableMarkedCurveFamily (pt K) (g + 1) n where
  obj C := join C
  map {C D} u := Pinch.act (pinch C) (pinch D) u
  map_id C := Pinch.act_id (pinch C)
  map_comp {C D E} u v := Pinch.act_comp (pinch C) (pinch D) (pinch E) u v

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

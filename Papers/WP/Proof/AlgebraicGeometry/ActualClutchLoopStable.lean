import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopTransport

/-! Stability at the pinched field point, with the two gluing marks removed. -/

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

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

variable (s : Fin (n + 2) → (pt K ⟶ X))

abbrev survivors (i : Fin n) := s i.succ.succ

private theorem finite_doubly_pointed [IsSeparated q]
    (h : ∀ i, s i ≫ q = 𝟙 _) (hf : Finite (MarkedFamilyIso q q s s))
    (I : Type*) (w : I → MarkedFamilyIso q q (survivors s) (survivors s))
    (hw : Function.Injective w) (x : I)
    (ha : ∀ i, (w i).iso.hom (s 0 o) = (w x).iso.hom (s 0 o))
    (hb : ∀ i, (w i).iso.hom (s 1 o) = (w x).iso.hom (s 1 o)) : Finite I := by
  let e (i : I) := (w i).trans (w x).symm
  have hm (i : I) (j : Fin (n + 2)) : s j ≫ (e i).iso.hom = s j := by
    refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun l => (e i).marks l) u) j
    · apply (cancel_mono (w x).iso.hom).mp
      change (s 0 ≫ (w i).iso.hom ≫ (w x).iso.inv) ≫ _ = _
      rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
      apply section_ext (q := q)
      · rw [Category.assoc,(w i).hom_over,h]
      · rw [Category.assoc,(w x).hom_over,h]
      exact ha i
    apply (cancel_mono (w x).iso.hom).mp
    change (s 1 ≫ (w i).iso.hom ≫ (w x).iso.inv) ≫ _ = s 1 ≫ _
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    apply section_ext (q := q)
    · rw [Category.assoc,(w i).hom_over,h]
    · rw [Category.assoc,(w x).hom_over,h]
    exact hb i
  let f (i : I) : MarkedFamilyIso q q s s := ⟨(e i).iso,(e i).hom_over,hm i⟩
  refine Finite.of_injective f ?_
  intro i j hij
  apply hw
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  exact (cancel_mono (w x).iso.inv).mp
    (congrArg (fun u : MarkedFamilyIso q q s s => u.iso.hom) hij)

variable [IsAlgClosed K]

theorem finite_retained (C : Pinch q (s 0) (s 1))
    (H : PrestableFieldFibre q g) (h : ∀ i, s i ≫ q = 𝟙 _)
    (hf : Finite (MarkedFamilyIso q q s s)) (ht : ∀ i, survivors s i o ∈ C.V) :
    Finite (MarkedFamilyIso C.d C.d (C.retained (survivors s)) (C.retained (survivors s))) := by
  let _ := H.proper
  apply C.finite_of_stabilizer H
  let A := C.stabilizer (C.retained (survivors s))
  choose w hw ha hb using C.transport H (h 0) (h 1) (survivors s) ht
  have hinj : Function.Injective w := by
    intro u v he
    apply Subtype.ext
    apply MarkedFamilyIso.ext_iso
    apply C.desc_unique H _ _ u.val.hom_over v.val.hom_over
    rw [← hw,← hw,he]
  let T := {x : X // x = s 0 o ∨ x = s 1 o}
  let _ : Finite T := ((Set.finite_singleton (s 0 o)).union
    (Set.finite_singleton (s 1 o))).to_subtype
  let j (u : A) : T × T := (⟨_,ha u⟩,⟨_,hb u⟩)
  apply finite_partition j
  intro u
  let L := {v : A // j v = j u}
  exact finite_doubly_pointed s h hf L (fun v => w v.val)
    (fun _ _ hv => Subtype.ext (hinj hv)) ⟨u,rfl⟩
    (fun v => congrArg (fun t : T × T => t.1.val) v.property)
    (fun v => congrArg (fun t : T × T => t.2.val) v.property)

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

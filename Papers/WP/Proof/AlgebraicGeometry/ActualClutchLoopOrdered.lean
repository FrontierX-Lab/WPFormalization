import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopBranches

/-! The weight of the ordered self-node stratum is the automorphism weight before pinching. -/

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

theorem act_onto (v : Arrows P Q) (hv : ordered P Q v) : ∃ u : C ⟶ D, act P Q u = v := by
  obtain ⟨w,hw,_⟩ := unpin P Q v hv.1
  have hp : w.hom ≫ D.prestable.projection = C.prestable.projection := by
    have he : v.iso.hom ≫ Q.d = P.d := v.hom_over
    rw [← Q.over_base,← Category.assoc,hw,Category.assoc,he,P.over_base]
  have ht (i : Fin (n + 2)) (hi : i.val < 2) :
      C.prestable.marks i ≫ w.hom = D.prestable.marks i := by
    let _ := D.prestable.proper
    apply section_ext _ (D.prestable.section_eq i) (hv.2 w hw i hi)
    rw [Category.assoc,hp,C.prestable.section_eq]
  have hm (i : Fin (n + 2)) : C.prestable.marks i ≫ w.hom = D.prestable.marks i := by
    refine Fin.cases (ht _ (by simp)) (fun j =>
      Fin.cases (ht _ (by simp)) (retained_mark P Q v hw) j) i
  let u : C ⟶ D := ⟨w,hp,hm⟩
  refine ⟨u,?_⟩
  let _ := reduced P
  let _ := P.epi
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change induced P Q u = v.iso.hom
  exact (cancel_epi P.m).mp ((induced_eq P Q u).trans hw)

def ordered_equiv : (C ⟶ D) ≃ {v : Arrows P Q // ordered P Q v} :=
  Equiv.ofBijective (fun u => ⟨act P Q u,act_ordered P Q u⟩) ⟨
    fun _ _ h => act_injective P Q (congrArg Subtype.val h),fun v => by
      obtain ⟨u,hu⟩ := act_onto P Q v.val v.property
      exact ⟨u,Subtype.ext hu⟩⟩

theorem ordered_weight :
    (Nat.card {v : Arrows P P // ordered P P v} : ℝ)⁻¹ = (Nat.card (C ⟶ C) : ℝ)⁻¹ := by
  rw [Nat.card_congr (ordered_equiv P P).symm]

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

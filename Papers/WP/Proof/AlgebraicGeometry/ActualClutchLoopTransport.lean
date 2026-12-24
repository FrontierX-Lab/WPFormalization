import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopStabilizer

/-! Lift automorphisms at the node, including the action on both branches. -/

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

variable [IsAlgClosed K] (H : PrestableFieldFibre q g) (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
variable (t : Fin n → (pt K ⟶ X))

abbrev retained (i : Fin n) := t i ≫ P.m

include H ha hb in
theorem transport (ht : ∀ i, t i o ∈ P.V) (u : P.stabilizer (P.retained t)) :
    ∃ w : MarkedFamilyIso q q t t, w.iso.hom ≫ P.m = P.m ≫ u.val.iso.hom ∧
      (w.iso.hom (a o) = a o ∨ w.iso.hom (a o) = b o) ∧
      (w.iso.hom (b o) = a o ∨ w.iso.hom (b o) = b o) := by
  obtain ⟨v,hv,_⟩ := P.iso_lift P H ha hb H ha hb u.val.iso u.property
  have hvq : v.hom ≫ q = q := by
    rw [← P.over_base,← Category.assoc,hv,Category.assoc,u.val.hom_over]
  have hvt (i : Fin n) : t i ≫ v.hom = t i := by
    symm
    apply P.same_off
    · rw [Category.assoc,hv,← Category.assoc]
      exact (u.val.marks i).symm
    intro y
    rw [Scheme.Hom.comp_apply,Subsingleton.elim y o]
    apply (P.mem_off _).mp
    change t i o ∈ P.m ⁻¹ᵁ P.w.opensRange
    rw [P.local_preimage]
    exact ht i
  refine ⟨⟨v,hvq,hvt⟩,hv,?_,?_⟩
  · apply (P.point_fibre _).mp
    change P.m (v.hom (a o)) = _
    rw [← Scheme.Hom.comp_apply,hv,Scheme.Hom.comp_apply,P.first,u.property]
  apply (P.point_fibre _).mp
  change P.m (v.hom (b o)) = _
  rw [← Scheme.Hom.comp_apply,hv,Scheme.Hom.comp_apply,P.second,u.property]

include H in
omit [IsAlgClosed K] in
theorem desc_unique (u v : P.Y ≅ P.Y) (hu : u.hom ≫ P.d = P.d) (hv : v.hom ≫ P.d = P.d)
    (he : P.m ≫ u.hom = P.m ≫ v.hom) : u = v := by
  let _ := H.proper
  let _ := P.proper
  let _ := P.onto
  let _ := atWorstNodal_isReduced P.d (P.nodal H.nodal)
  apply Iso.ext
  exact ext_of_isDominant_of_isSeparated P.d (hu.trans hv.symm) P.m he

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopOrdered

/-! The retained line identifications intertwine the actual cotangent actions. -/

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

open ComplexEtale ComplexEtale.Forget

def identify : C.prestable.curve ⟶ (family C P).prestable.curve := P.m

theorem cotangent_hom (i : Fin n) :
    (cotangent C P i).hom =
      (Scheme.Modules.pullbackId (pt K)).inv.app (conormal ((family C P).prestable.marks i)) ≫
      conormalMap ((family C P).prestable.marks i) (C.prestable.marks i.succ.succ) (identify P)
        (𝟙 _) (by rw [Category.id_comp]; rfl) := rfl

theorem act_inv (u : C ⟶ D) : identify Q ≫ (act P Q u).iso.inv = u.iso.inv ≫ identify P :=
  induced_eq Q P u.symm

theorem natural (u : C ⟶ D) (i : Fin n) :
    stableMarkedCotangent_iso (act P Q u) i ≪≫ cotangent D Q i =
      cotangent C P i ≪≫ stableMarkedCotangent_iso u i.succ.succ := by
  apply Iso.ext
  simp only [cotangent_hom,stableMarkedCotangent_iso,Iso.trans_hom,Iso.symm_hom,
    Iso.app_inv,asIso_hom,Category.assoc (obj := (pt K).Modules)]
  unfold markedCotangent
  rw [conormal_post,conormal_post,Derivative.align (act_inv P Q u)]

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

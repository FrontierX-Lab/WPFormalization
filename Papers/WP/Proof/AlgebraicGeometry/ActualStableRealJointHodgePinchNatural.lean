import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopFunctor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchCanonical

/-! The splitting is natural under actual ordered pinching arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

namespace Pinch
variable {g n : ℕ} {C D : StableMarkedCurveFamily (pt K) g (n + 2)}
    (P : Pair C) (Q : Pair D) (u : C ⟶ D)

theorem induced_base :
    P.base ≫ (act P Q u).iso.hom = Q.base := by
  change (point (actualPinchOriginResidue P.f P.l) ≫ P.j) ≫ _ = _
  rw [← P.identify_first,Category.assoc,act_eq,← Category.assoc,u.marks]
  exact Q.identify_first

def nodePull : conormal Q.base ⟶ conormal P.base :=
  along Q.base P.base (act P Q u).iso.hom (induced_base P Q u)

def sourcePull (i : Fin (n + 2)) : markedCotangent D i ⟶ markedCotangent C i :=
  along (D.prestable.marks i) (C.prestable.marks i) u.iso.hom (u.marks i)

set_option maxHeartbeats 1100000 in
-- The normalization squares compare both marked sections with the pinched section.
theorem node_pull :
    nodePull P Q u ≫ (originCotangent C P).hom =
      (originCotangent D Q).hom ≫ biprod.map (sourcePull u 0) (sourcePull u 1) := by
  apply biprod.hom_ext
  · rw [Category.assoc,origin_fst,Category.assoc,biprod.map_fst,← Category.assoc,origin_fst]
    unfold sourcePull nodePull
    exact along_square Q.base P.base (D.prestable.marks 0) (C.prestable.marks 0)
      (act P Q u).iso.hom Q.m P.m u.iso.hom (induced_base P Q u)
      Q.identify_first P.identify_first (u.marks 0) (act_eq P Q u)
  rw [Category.assoc,origin_snd,Category.assoc,biprod.map_snd,← Category.assoc,origin_snd]
  unfold sourcePull nodePull
  exact along_square Q.base P.base (D.prestable.marks 1) (C.prestable.marks 1)
    (act P Q u).iso.hom Q.m P.m u.iso.hom (induced_base P Q u)
    Q.identify_second P.identify_second (u.marks 1) (act_eq P Q u)

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

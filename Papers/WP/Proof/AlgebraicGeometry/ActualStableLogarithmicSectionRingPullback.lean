import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingGroundPullback

/-! The original global logarithmic powers pull back along affine scalar
maps and exact marked-family isomorphisms in their actual finite frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev C {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) :=
  actualStableLogarithmicFiniteFrames F

private abbrev U {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (i : Fin (C F).size) :=
  ((C F).opens i).val

variable {R K : Type} [CommRing R] [CommRing K]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))] [IsLocallyNoetherian (Spec (CommRingCat.of K))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev changed := cartesianStableFamily F f

/-- Pullback of the original stable logarithmic section algebra along
any affine morphism between the given locally Noetherian schemes. -/
def actualStableLogarithmicFiniteFrameSectionAlgebra_pullback :
    actualStableLogarithmicFiniteFrameSectionAlgebra (R := R) F →+*
      actualStableLogarithmicFiniteFrameSectionAlgebra (R := K) (changed F f) :=
  actualRankOneSectionRing_groundPullbackToFrames (U F) (C F).frame
    (U (changed F f)) (C (changed F f)).frame
    F.prestable.projection (changed F f).prestable.projection
    (pullback.fst F.prestable.projection f)
    (actualStableCanonicalLogarithmicLine_baseChangeIso F f)
    (C F).covers (C (changed F f)).covers

end WP.AlgebraicGeometry.MarkedCurves

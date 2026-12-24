import Papers.WP.Proof.AlgebraicGeometry.ActualPencilConnected
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFlat

/-! An actual proper framed pencil over any affine ground with nodal field fibres
has the prescribed genus on every fibre, and retains all the given markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame

variable {A : Type} [CommRing A] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of A)}
    {C : Coordinates X} {m r n : ℕ} (B : AffineFrame q C (weight m r) none)

include B in
theorem geometricallyConnected : GeometricallyConnected q := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro K _ y
  exact (B.baseChange (IsPullback.of_hasPullback q y)).connected

include B in
theorem prestable_fibres [IsProper q] (hn : HasActualNodalFieldFibres q)
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) :
    PrestableFieldFibre (pullback.snd q y) r :=
  (B.baseChange (IsPullback.of_hasPullback q y)).prestable (hn K y)

/-- The original projection and sections with no replacements of their source,
target, or marks. -/
def family (B : AffineFrame q C (weight m r) none) [IsProper q] [LocallyOfFinitePresentation q]
    (hn : HasActualNodalFieldFibres q) (s : Fin n → (Spec (CommRingCat.of A) ⟶ X))
    (hs : ∀ j, s j ≫ q = 𝟙 _)
    (hd : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j)))
    (hm : ∀ j, SmoothSectionNeighbourhood q (s j)) :
    PointedPrestableFamily (Spec (CommRingCat.of A)) r n where
  curve := X
  projection := q
  proper := inferInstance
  flat := B.flat
  lfp := inferInstance
  connected := B.geometricallyConnected
  reduced := geometricallyReduced_of_actualNodalFieldFibres q hn
  geometricFibres := B.prestable_fibres hn
  marks := s
  section_eq := hs
  disjoint := hd
  smoothMarks := hm

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.AffineFrame

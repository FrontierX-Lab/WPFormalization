import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechLastVertex
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineUnionOrderedCechH1
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLineAffineOpens
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionResidueOrderedCechH1

/-! All positive ordered Čech cohomology of the original third-mark
line vanishes on the actual trinion fibre. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.ComponentStability WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
  (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S)

private abbrev G := cartesianStableFamily (actualGenusZeroTrinionStableMarkedFamily F) y
private abbrev X := (G F K y).prestable.curve
private abbrev L := actualSingleMarkDivisorLine (G F K y) 2
private abbrev M := (affineGroundModuleSheafFunctor (G F K y).prestable.projection).obj (L F K y)

set_option maxHeartbeats 1300000 in
-- The actual marked fibre isomorphism identifies the same underlying opens.
/-- Every proper open of the original trinion field fibre is genuinely affine. -/
theorem actualGenusZeroTrinionFibre_properOpen_isAffineOpen (V : (X F K y).Opens)
    (hV : V ≠ ⊤) : IsAffineOpen V := by
  let a := (actualGenusZeroTrinionFibre_markedIso_unique F K y).default
  let f := a.iso.hom
  change IsAffineOpen V
  apply (f.isAffineOpen_iff_of_isOpenImmersion).mp
  apply actualProjectiveLine_properOpen_isAffineOpen K
  intro e
  apply hV
  rw [← f.preimage_image_eq V, e, Scheme.Hom.preimage_top]

set_option maxHeartbeats 1450000 in
-- On a proper union the line stays quasi-coherent under the original restriction.
/-- On any finite family of opens of the literal field fibre, every
positive cycle of the original ordered complex is a coboundary. -/
theorem actualGenusZeroTrinionFibre_orderedCech_positiveExact {m : ℕ}
    (U : Fin m → (X F K y).Opens) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex (M F K y) U) := by
  refine actualFiniteOrderedCechComplex_exact_of_exactOneOnIntersections (M F K y)
    (fun _ => True) (fun _ _ _ _ => trivial) ?_ m U (fun _ => trivial)
  intro l T _
  by_cases hT : iSup T = ⊤
  · exact actualGenusZeroTrinionFibre_orderedCech_exact_one F K y T hT
  let : (L F K y).IsLocallyFree :=
    actualSingleMarkDivisorLine_locallyFree_over_any_base (G F K y) 2
  exact actualFiniteOrderedCech_exact_one_of_affine_union (G F K y).prestable.projection
    (L F K y) T (actualGenusZeroTrinionFibre_properOpen_isAffineOpen F K y (iSup T) hT)

end WP.AlgebraicGeometry.MarkedCurves

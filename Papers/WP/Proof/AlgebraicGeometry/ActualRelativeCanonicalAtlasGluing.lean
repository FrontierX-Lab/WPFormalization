import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFramedAffineComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineComparisonGluing

/-! The actual pointwise canonical line comparisons determine a module
sheaf on the original curve, using the genuine affine intersections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  (F : ∀ x : X, ActualRelativeCanonicalPointFrame p x)

private abbrev O (x : X) := (F x).originalOpen
private abbrev unitOver (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)

/-- The exact original ring map of an affine open inclusion at the scheme
level, using the native affine representations on both sides. -/
def actualAffineSubopenMap {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) : Spec Γ(X, V) ⟶ Spec Γ(X, U) :=
  hV.isoSpec.inv ≫ X.homOfLE h ≫ hU.isoSpec.hom

instance actualAffineSubopenMap_isOpenImmersion {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    IsOpenImmersion (actualAffineSubopenMap hU hV h) := by
  unfold actualAffineSubopenMap
  infer_instance

@[reassoc, simp] theorem actualAffineSubopenMap_comp {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    actualAffineSubopenMap hU hV h ≫ hU.fromSpec = hV.fromSpec := by
  simp only [actualAffineSubopenMap, Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec,
    Scheme.homOfLE_ι]
  exact hV.isoSpec_inv_ι

/-- The two routes into the original chart through an affine subopen are
literally the same map because its original open immersion is a mono. -/
theorem ActualRelativeCanonicalPointFrame.affineToChart_subopen {x : X}
    (G : ActualRelativeCanonicalPointFrame p x) {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) (k : U ≤ G.originalOpen) :
    actualAffineSubopenMap hU hV h ≫ G.affineToChart hU k = G.affineToChart hV (h.trans k) := by
  let : IsOpenImmersion G.chart.toOriginal := G.chart.toOriginal_isOpenImmersion
  apply (cancel_mono G.chart.toOriginal).mp
  simp only [Category.assoc, ActualRelativeCanonicalPointFrame.affineToChart_comp,
    actualAffineSubopenMap_comp]

variable [X.IsSeparated]

/-- The transition on the exact pairwise frame intersection is the original
geometric comparison expressed in the two selected frames. -/
def actualCanonicalAtlasTransition (i j : X) :
    unitOver (O F i ⊓ O F j) ≅ unitOver (O F i ⊓ O F j) :=
  let a := (F i).intersection_isAffine (F j)
  let c := (F j).affineLineComparison (F i) a inf_le_right inf_le_left
  (F j).chart.frameComparisonOver (F j).principal (F i).chart (F i).principal
    inf_le_right inf_le_left (F j).iso (F i).iso c

/-- The actual comparison is the identity on a frame's self intersection. -/
@[simp] theorem actualCanonicalAtlasTransition_diag (i : X) :
    actualCanonicalAtlasTransition F i i = Iso.refl _ := by
  let a := (F i).intersection_isAffine (F i)
  let h : O F i ⊓ O F i ≤ O F i := inf_le_left
  change (F i).chart.frameComparisonOver (F i).principal (F i).chart (F i).principal
    h h (F i).iso (F i).iso ((F i).affineLineComparison (F i) a h h) = _
  simp only [ActualRelativeCanonicalPointFrame.affineLineComparison_refl,
    ActualRelativeCanonicalAffineChart.frameComparisonOver_refl]

/-- The original canonical sheaf uses the actual geometric comparisons on
all original pairwise frame intersections. -/
def actualCanonicalAtlasLine : X.Modules :=
  actualZariskiLineOfUnitComparisons (O F) (actualCanonicalAtlasTransition F)

/-- A proper nodal family over the actual affine base supplies its principal
frames without further coordinate choices by the caller. -/
def actualRelativeCanonicalFrameChoice
    [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      AtWorstNodal (pullback.snd p f)) (x : X) : ActualRelativeCanonicalPointFrame p x :=
  (exists_actualRelativeCanonicalPointFrame p hNodal x).some

end WP.AlgebraicGeometry.MarkedCurves

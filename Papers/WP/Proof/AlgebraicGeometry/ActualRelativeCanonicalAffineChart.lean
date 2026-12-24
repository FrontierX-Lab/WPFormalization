import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodalAdjunctionLine
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothAffineKaehlerLine

/-! An actual affine chart carries the ordinary smooth Kähler line or the
descended native nodal adjunction line on the same original curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}}

/-- An original affine neighbourhood with its concrete smooth or nodal presentation. -/
inductive ActualRelativeCanonicalAffineChart (p : X ⟶ Spec (CommRingCat.of R)) (x : X) : Type 1
  | smooth (A : CommRingCat.{0}) (r : R →+* A) (u : Spec A ⟶ X) (z : Spec A)
      (point_eq : u z = x) (openImmersion : IsOpenImmersion u)
      (projection_eq : u ≫ p = Spec.map (CommRingCat.ofHom r))
      (dimension : SmoothOfRelativeDimension 1 (u ≫ p))
  | nodal {Y : Scheme.{0}} (j : Y ⟶ X) (c : ActualRelativeStandardNodeChart p j)
      (N : ActualAffineNodalAdjunctionNeighbourhood p j x c)

variable {p : X ⟶ Spec (CommRingCat.of R)} {x : X}

namespace ActualRelativeCanonicalAffineChart

set_option maxHeartbeats 1100000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The original coefficient ring of the affine neighbourhood. -/
def ring : ActualRelativeCanonicalAffineChart p x → CommRingCat.{0}
  | .smooth A _ _ _ _ _ _ _ => A
  | .nodal _ _ N => letI := N.ringA; CommRingCat.of N.A

set_option maxHeartbeats 1100000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The original affine neighbourhood map to the original curve. -/
def toOriginal (K : ActualRelativeCanonicalAffineChart p x) : Spec K.ring ⟶ X :=
  match K with
  | .smooth _ _ u _ _ _ _ _ => u
  | .nodal _ _ N => N.base

set_option maxHeartbeats 1100000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The original affine neighbourhood contains the specified original point. -/
theorem original_point (K : ActualRelativeCanonicalAffineChart p x) :
    x ∈ Set.range K.toOriginal := by
  cases K with
  | smooth _ _ u z point_eq _ _ _ => exact ⟨z, point_eq⟩
  | nodal _ _ N => exact ⟨N.point, N.point_eq⟩

set_option maxHeartbeats 1100000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- Both affine charts are Zariski opens of the original curve. -/
theorem toOriginal_isOpenImmersion (K : ActualRelativeCanonicalAffineChart p x) :
    IsOpenImmersion K.toOriginal := by
  cases K with
  | smooth _ _ _ _ _ h _ _ => exact h
  | nodal _ _ N => exact N.baseOpen

set_option maxHeartbeats 1100000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The line is the ordinary relative Kähler sheaf or the actual descended
native node adjunction on this same affine neighbourhood. -/
def line (K : ActualRelativeCanonicalAffineChart p x) : (Spec K.ring).Modules :=
  match K with
  | .smooth A r _ _ _ _ _ _ =>
    letI : Algebra R A := r.toAlgebra
    actualSmoothAffineKaehlerLine (R := R) (A := A)
  | .nodal _ _ N => N.adjunctionSheaf

set_option maxHeartbeats 1100000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The actual line has Zariski local free frames. -/
theorem line_locallyFree (K : ActualRelativeCanonicalAffineChart p x) : K.line.IsLocallyFree := by
  cases K with
  | smooth A r u z point_eq openImmersion projection_eq dimension =>
    let : Algebra R A := r.toAlgebra
    exact actualSmoothAffineKaehlerLine_locallyFree (R := R) (A := A) (projection_eq ▸ dimension)
  | nodal _ _ N => exact N.adjunctionSheaf_locallyFree

end ActualRelativeCanonicalAffineChart

set_option maxHeartbeats 1100000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The original proper nodal family over an affine base is covered
by both actual affine relative canonical-line neighbourhoods. -/
theorem actualRelativeCanonicalAffineChart_cover_arbitraryBase
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      AtWorstNodal (pullback.snd p f)) (x : X) :
    Nonempty (ActualRelativeCanonicalAffineChart p x) := by
  obtain ⟨Y, j, y, hy, hJ, hChart⟩ :=
    actualRelativeStandardNodeChart_cover_openRelativeOne_arbitraryBase p hNodal x
  let : Etale j := hJ
  rcases hChart with ⟨hOpen, hSmooth⟩ | hNodalChart
  · let : IsOpenImmersion j := hOpen
    obtain ⟨A, a, ha, z, hz⟩ := Scheme.exists_Spec_apply_eq y
    let : IsOpenImmersion a := ha
    let u := a ≫ j
    let r := Spec.preimage (u ≫ p)
    have hPoint : u z = x := (congrArg j hz).trans hy
    have hProj : u ≫ p = Spec.map r := (Spec.map_preimage _).symm
    have hDim : SmoothOfRelativeDimension 1 (u ≫ p) := by
      rw [Category.assoc]
      exact HasRingHomProperty.comp_of_isOpenImmersion (P :=
        @SmoothOfRelativeDimension 1) a (j ≫ p) hSmooth
    exact ⟨.smooth A r.hom u z hPoint inferInstance hProj hDim⟩
  · let c := Classical.choice hNodalChart
    obtain ⟨N⟩ := exists_actualAffineNodalAdjunctionNeighbourhood c y
    exact hy ▸ ⟨.nodal j c N⟩

set_option maxHeartbeats 1100000 in
-- The actual relative chart uses dependent affine and scalar data.
/-- The same original diagram over a locally Noetherian base. -/
theorem actualRelativeCanonicalAffineChart_cover
    [IsLocallyNoetherian (Spec (CommRingCat.of R))]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] [Flat p] [LocallyOfFinitePresentation p]
    (hNodal : ∀ (K : Type) [Field K] (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      AtWorstNodal (pullback.snd p f)) (x : X) :
    Nonempty (ActualRelativeCanonicalAffineChart p x) :=
  actualRelativeCanonicalAffineChart_cover_arbitraryBase p hNodal x

end WP.AlgebraicGeometry.MarkedCurves

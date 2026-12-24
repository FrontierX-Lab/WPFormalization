import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicProductSections

/-! Partial contraction of a conic smoothing onto the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalCohomology
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

local notation "Y" => BaseChange.Fibre K R ρ
local notation "A" => BaseChange.AffineQuotient K R ρ
local notation "p" => BaseChange.structureMorphism K R ρ
local notation "a" => BaseChange.scalarValue K R ρ
local notation "q" => BaseChange.quotientChart K R ρ
local notation "W" => BaseChange.polynomialChart K R ρ
local notation "H" => RelativeP1.polynomialChart K R ρ
local notation "L" => RelativeP1.Line K R ρ
variable (τ : Polynomial K →+* R)
    (h : RelativeP1.coefficientMap K R τ = RelativeP1.coefficientMap K R ρ)


local notation "u" => left K R ρ τ h
local notation "v" => right K R ρ τ h
local notation "proj" => projection K R ρ τ h
local notation "N" => near K R ρ
local notation "F" => far K R ρ τ h
local notation "W'" => BaseChange.polynomialChart K R τ false

open WP.Geometry.Prestable
local notation "b" => BaseChange.scalarValue K R τ
local notation "T" => Spec (CommRingCat.of R)
local notation "E" => Spec (CommRingCat.of (Polynomial R))

theorem affine_smooth (i : Bool) : Smooth (W i ≫ p) := by
  rw [BaseChange.polynomialChart_ground]
  have ht : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
      (MvPolynomial.uniqueAlgEquiv R (Fin 1))
  have : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom
      (algebraMap R (Polynomial R)))) := by
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr ht)
  exact SmoothOfRelativeDimension.smooth 1 _

private def smooth_of_pair {S D Z U V : Scheme.{0}} (g : Z ⟶ S) (f : D ⟶ Z)
    (j : U ⟶ D) [IsOpenImmersion j] (hj : IsOpenImmersion (j ≫ f))
    (w : V ⟶ Z) [IsOpenImmersion w] (hw : Smooth (w ≫ g))
    (s : S ⟶ D) (r : S ⟶ U) (e : S ⟶ V) (hr : r ≫ j = s) (he : s ≫ f = e ≫ w) :
    SmoothSectionNeighbourhood (f ≫ g) s := by
  have hh : r ≫ j ≫ f = e ≫ w := by rw [← Category.assoc, hr, he]
  refine { U := pullback (j ≫ f) w
           j := pullback.fst (j ≫ f) w ≫ j
           sectionLift := pullback.lift r e hh
           factor := by rw [pullback.lift_fst_assoc, hr]
           smooth := ?_ }
  rw [Category.assoc, ← Category.assoc j, ← Category.assoc, pullback.condition, Category.assoc]
  infer_instance

def smoothLeft (s : T ⟶ total K R ρ τ h) (i : Bool) (x y : T ⟶ E)
    (hx : s ≫ u = x ≫ W i) (hy : s ≫ v = y ≫ W') :
    SmoothSectionNeighbourhood (proj) s :=
  smooth_of_pair (p) (u) (overRight K R ρ τ h) (overRight_open K R ρ τ h)
    (W i) (affine_smooth K R ρ i) s (pullback.lift s y hy) x (pullback.lift_fst _ _ _) hx

def smoothRight (s : T ⟶ total K R ρ τ h) (x y : T ⟶ E)
    (hx : s ≫ u = x ≫ W false) (hy : s ≫ v = y ≫ BaseChange.polynomialChart K R τ true) :
    SmoothSectionNeighbourhood (proj) s := by
  rw [projection_right]
  exact smooth_of_pair (BaseChange.structureMorphism K R τ) (v) (overLeft K R ρ τ h)
    (overLeft_open K R ρ τ h) (BaseChange.polynomialChart K R τ true)
    (affine_smooth K R τ true) s (pullback.lift s x hx) y (pullback.lift_fst _ _ _) hy

/-- All five marked sections have actual smooth neighbourhoods. -/
def smoothMarks (i : Fin 5) : SmoothSectionNeighbourhood (proj) (marks K R ρ τ h i) := by
  apply Classical.choice
  fin_cases i
  · exact ⟨smoothLeft K R ρ τ h _ _ _ _
      (onLeft_left K R ρ τ h 0) (onLeft_right K R ρ τ h 0)⟩
  · exact ⟨smoothLeft K R ρ τ h _ _ _ _
      (onLeft_left K R ρ τ h 1) (onLeft_right K R ρ τ h 1)⟩
  · exact ⟨smoothLeft K R ρ τ h _ _ _ _
      (onCentre_left K R ρ τ h) (onCentre_right K R ρ τ h)⟩
  · exact ⟨smoothRight K R ρ τ h _ _ _
      (onRight_left K R ρ τ h 0) (onRight_right K R ρ τ h 0)⟩
  · exact ⟨smoothRight K R ρ τ h _ _ _
      (onRight_left K R ρ τ h 1) (onRight_right K R ρ τ h 1)⟩

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction

import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicProductFlat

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

def value (r : R) : T ⟶ E := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r))

@[reassoc]
theorem value_base (r : R) :
    value R r ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Polynomial R))) = 𝟙 _ := by
  rw [value, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun _ => Polynomial.eval_C)

@[reassoc]
theorem value_tail (r : R) : value R r ≫ tailX K R ρ = value R (a * r) := by
  rw [value, tailX, value, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro t
    change Polynomial.eval r (Polynomial.aeval (C a * X) (C t)) = Polynomial.eval (a * r) (C t)
    simp
  change Polynomial.eval r (Polynomial.aeval (C a * X) X) = Polynomial.eval (a * r) X
  simp

theorem value_one : value R 1 ≫ H true = value R 1 ≫ H false := by
  let z := Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id R) 1))
  have hz (i : Bool) : z ≫ overlapMorphism R i = value R 1 := by
    rw [show z = _ from rfl, overlapMorphism, value, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro t
      change LaurentPolynomial.eval₂ (RingHom.id R) 1 (overlapRingMap R i (C t)) =
        Polynomial.eval 1 (C t)
      rw [overlapRingMap_C, LaurentPolynomial.eval₂_C, Polynomial.eval_C]
      rfl
    change LaurentPolynomial.eval₂ (RingHom.id R) 1 (overlapRingMap R i X) = Polynomial.eval 1 X
    cases i <;> simp [overlapRingMap_X, LaurentPolynomial.eval₂_T]
  have he := congrArg (z ≫ ·) (overlap_square K R ρ)
  rw [← Category.assoc, hz, ← Category.assoc, hz] at he
  exact he.symm

def onLeft (r : R) : T ⟶ total K R ρ τ h :=
  pullback.lift (value R r ≫ W true) (value R (a * r) ≫ W') (by
    rw [Category.assoc, Category.assoc, far_affine]
    change value R r ≫ W true ≫ morphism K R ρ false = _
    rw [polynomial_morphism, infinity, ← Category.assoc, value_tail])

def onRight (r : R) : T ⟶ total K R ρ τ h :=
  pullback.lift (value R (b * r) ≫ W false) (value R r ≫ BaseChange.polynomialChart K R τ true)
    (by
      rw [Category.assoc, Category.assoc, near_affine, far, polynomial_morphism_assoc,
        infinity, Category.assoc, align_chart, ← Category.assoc, value_tail])

def onCentre : T ⟶ total K R ρ τ h :=
  pullback.lift (value R 1 ≫ W false) (value R 1 ≫ W') (by
    rw [Category.assoc, Category.assoc, near_affine, far_affine, value_one])

@[reassoc]
theorem onLeft_left (r : R) : onLeft K R ρ τ h r ≫ u = value R r ≫ W true :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem onLeft_right (r : R) : onLeft K R ρ τ h r ≫ v = value R (a * r) ≫ W' :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem onRight_left (r : R) : onRight K R ρ τ h r ≫ u = value R (b * r) ≫ W false :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem onRight_right (r : R) : onRight K R ρ τ h r ≫ v =
    value R r ≫ BaseChange.polynomialChart K R τ true := pullback.lift_snd _ _ _

@[reassoc]
theorem onCentre_left : onCentre K R ρ τ h ≫ u = value R 1 ≫ W false :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem onCentre_right : onCentre K R ρ τ h ≫ v = value R 1 ≫ W' :=
  pullback.lift_snd _ _ _

/-- Two labels on each tail and the normalized label at one on the middle. -/
def marks : Fin 5 → (T ⟶ total K R ρ τ h) :=
  ![onLeft K R ρ τ h 0, onLeft K R ρ τ h 1, onCentre K R ρ τ h,
    onRight K R ρ τ h 0, onRight K R ρ τ h 1]

theorem section_eq (i : Fin 5) : marks K R ρ τ h i ≫ proj = 𝟙 _ := by
  have hx (s : T ⟶ total K R ρ τ h) (r : R) (i : Bool) (hs : s ≫ u = value R r ≫ W i) :
      s ≫ proj = 𝟙 _ := by
    rw [projection, ← Category.assoc, hs, Category.assoc, BaseChange.polynomialChart_ground,
      value_base]
  fin_cases i
  · exact hx _ _ _ (onLeft_left K R ρ τ h 0)
  · exact hx _ _ _ (onLeft_left K R ρ τ h 1)
  · exact hx _ _ _ (onCentre_left K R ρ τ h)
  · exact hx _ _ _ (onRight_left K R ρ τ h 0)
  · exact hx _ _ _ (onRight_left K R ρ τ h 1)

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction

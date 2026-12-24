import Papers.WP.Proof.AlgebraicGeometry.ActualTwoConicChangeMarks

/-! The affine two-parameter family at a three-component rational curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FiveChart

variable (K : Type) [Field K]


open Polynomial
variable {R : Type} [CommRing R] (ρ τ : Polynomial K →+* R)
    (h : RelativeP1.coefficientMap K R τ = RelativeP1.coefficientMap K R ρ)

local notation "a" => BaseChange.scalarValue K R ρ
local notation "b" => BaseChange.scalarValue K R τ

theorem read_polynomial : Polynomial.eval₂RingHom (RelativeP1.coefficientMap K R ρ) (a) = ρ := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro t
    change Polynomial.eval₂ (RelativeP1.coefficientMap K R ρ) (a) (C t) = ρ (C t)
    rw [Polynomial.eval₂_C]
    rfl
  exact Polynomial.eval₂_X _ _

def point (ha : IsUnit (a - 1)) (hb : IsUnit (b - 1)) (hab : IsUnit (a * b - 1)) :
    Ring K →+* R :=
  evaluate K (RelativeP1.coefficientMap K R ρ) ![a, b] ⟨ha, hb, hab⟩

variable (ha : IsUnit (BaseChange.scalarValue K R ρ - 1))
    (hb : IsUnit (BaseChange.scalarValue K R τ - 1))
    (hab : IsUnit (BaseChange.scalarValue K R ρ * BaseChange.scalarValue K R τ - 1))

theorem point_left : (point K ρ τ ha hb hab).comp (polynomial K 0) = ρ := by
  rw [point, evaluate_polynomial]
  exact read_polynomial K ρ

include h in
theorem point_right : (point K ρ τ ha hb hab).comp (polynomial K 1) = τ := by
  rw [point, evaluate_polynomial, ← h]
  exact read_polynomial K τ

theorem point_base : Spec.map (CommRingCat.ofHom (point K ρ τ ha hb hab)) ≫
    ground K =
    RelativeP1.basePoint K R ρ := by
  rw [point, ground, ← Spec.map_comp, ← CommRingCat.ofHom_comp, evaluate_ground]
  rfl

/-- The affine two-parameter family gives the actual base-changed, ordered model
over every test algebra, including nonreduced algebras. -/
def point_iso (h : RelativeP1.coefficientMap K R τ = RelativeP1.coefficientMap K R ρ) :
    ConicContraction.stable K R ρ τ h ha hb hab ⟶
      cartesianStableFamily (family K) (Spec.map (CommRingCat.ofHom (point K ρ τ ha hb hab))) :=
  ConicContraction.change_isomorphism K (Ring K) (polynomial K 0) (polynomial K 1)
    ((coefficient K 1).trans (coefficient K 0).symm) R (point K ρ τ ha hb hab) ρ
    (point_left K ρ τ ha hb hab) τ (point_right K ρ τ h ha hb hab) h
    (by rw [parameter_eq]; exact (units K).1)
    (by rw [parameter_eq]; exact (units K).2.1)
    (by rw [parameter_eq, parameter_eq]; exact (units K).2.2)
    ha hb hab

end WP.AlgebraicGeometry.MarkedCurves.FiveChart

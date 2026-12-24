import Papers.WP.Proof.AlgebraicGeometry.ActualThreeOpenConicGluing

/-! Compatibility of the corrected conic coordinates with the closed subscheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing WP.Geometry.NodeAlgebra
open WP.Geometry.ProjectiveMarkedSmoothing
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {R : Type} [CommRing R]
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)
local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "Z" => familyZEmbedding ℂ
local notation "W" => familyInfinityEmbedding ℂ
local notation "X" => (Polynomial.X : P)

open ProjectiveSmoothingSections
local notation "C" => Polynomial.C
local notation "X₀" => (Polynomial.X : Polynomial ℂ)
variable {S : Type} [CommRing S]

variable {A B D H : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing H]
  [Algebra A B] [Algebra A D] [Algebra A H]
local notation "ι" => algebraMap A B
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

variable {e t : A} {x y : B} {D' H' : Type} [CommRing D'] [CommRing H']
  [Algebra A D'] [Algebra A H']
local notation "δ" => ι e
local notation "κ'" => algebraMap A D'
local notation "η'" => algebraMap A H'

/-- Closed subscheme given by the principal ideal of the small extension. -/
def cut (e : R) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {e})))

theorem quotient_same {e x y : R} (h : e ∣ x - y) :
    Ideal.Quotient.mk (Ideal.span {e}) x = Ideal.Quotient.mk (Ideal.span {e}) y := by
  rw [← sub_eq_zero, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)

theorem center_reduction (σ : ℂ →+* A) {u w : B} (h : δ ∣ u - x) (k : δ ∣ w - y) :
    cut δ ≫ centerMap σ u w = cut δ ≫ centerMap σ x y := by
  let f := Ideal.Quotient.mkₐ A (Ideal.span {δ})
  change test f ≫ centerMap σ u w = test f ≫ centerMap σ x y
  rw [center_pull, center_pull, show f u = f x from quotient_same h,
    show f w = f y from quotient_same k]

theorem outer_reduction (σ : ℂ →+* A) (b : Bool) {r : A} {p q : D}
    (h : e ∣ r - t) (k : κ e ∣ q - p) :
    cut (κ e) ≫ infinityMap σ b r q = cut (κ e) ≫ infinityMap σ b t p := by
  have hf : κ e ∣ κ r - κ t := by rw [← map_sub]; exact map_dvd _ h
  rw [cut, infinityMap, infinityMap, infinity_restrict, infinity_restrict,
    quotient_same hf, quotient_same k]

theorem parameter_reduction (σ : ℂ →+* A) {r : A} (h : e ∣ r - t) :
    cut e ≫ parameterPoint σ r = cut e ≫ parameterPoint σ t := by
  let f := Ideal.Quotient.mk (Ideal.span {e})
  rw [cut, parameterPoint, parameterPoint, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change f.comp (atBase σ r) = f.comp (atBase σ t)
  apply Polynomial.ringHom_ext
  · intro c
    simp
  simp only [RingHom.comp_apply, atBase_var]
  exact quotient_same h

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

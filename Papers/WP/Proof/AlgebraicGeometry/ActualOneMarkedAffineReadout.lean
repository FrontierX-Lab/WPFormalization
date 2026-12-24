import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedCotangentPath

/-! The cotangent action may be read on any common geometric source over the marked point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open ComplexEtale

variable (b : Bool) (i : Fin 1) {C D : ℂ}
local notation "T" => Spec (CommRingCat.of ℂ)
local notation "F" => idFamily b
local notation "τ" => sectionMap (infinityAugmentation ℂ C D)
local notation "j" => infinityOpen ℂ C D

set_option maxHeartbeats 160000 in
-- Paste the two maps at the point without identifying their ambient curves.
theorem path_evaluates {Y : Scheme.{0}}
    (m : (T) ⟶ Y) (f : Y ⟶ (F).prestable.curve)
    (g : (T) ⟶ X₁) (h : m ≫ f = g ≫ (F).prestable.marks i)
    (l : projectiveCurve ℂ C D ⟶ Y)
    (he : (τ) ≫ (j) ≫ l = 𝟙 (T) ≫ m) {u : ℂ}
    (r : Reads (A := coeffA b) (B := coeffB b) (C := C) (D := D)
      (l ≫ f ≫ pullback.fst (normalized b).family.prestable.projection (𝟙 X₁)) u) :
    evaluates ((F).prestable.marks i) (frame b i) m f g h (τ) ((j) ≫ l) he
      (parameterIso ℂ C D).symm u := by
  unfold evaluates
  exact path_action b i m f g h l he r

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedPointAction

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
theorem path_action {Y : Scheme.{0}} (m : (T) ⟶ Y) (f : Y ⟶ (F).prestable.curve)
    (g : (T) ⟶ X₁) (h : m ≫ f = g ≫ (F).prestable.marks i)
    (l : projectiveCurve ℂ C D ⟶ Y)
    (he : (τ) ≫ (j) ≫ l = 𝟙 (T) ≫ m) {u : ℂ}
    (r : Reads (A := coeffA b) (B := coeffB b) (C := C) (D := D)
      (l ≫ f ≫ pullback.fst (normalized b).family.prestable.projection (𝟙 X₁)) u) :
    let η := infinityAugmentation ℂ C D
    let s : unit (aff ℂ) ⟶ conormal (sectionMap η) := (parameterIso ℂ C D).inv
    sectionImage (𝟙 (T)) ((framePullback g (frame b i)).hom ≫
      conormalMap ((F).prestable.marks i) m f g h) ≫
        conormalMap m (sectionMap η) (j ≫ l) (𝟙 (T)) he =
    Scalars.multiply (T) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv u) ≫ s := by
  let w := ((j) ≫ l) ≫ f
  have hh : (τ) ≫ w = g ≫ (F).prestable.marks i := by
    unfold w
    rw [← Category.assoc, he, Category.id_comp, h]
  have hp := paste_frame_eq ((F).prestable.marks i) m (τ) f g h ((j) ≫ l) (𝟙 (T))
    he (frame b i) (show ((j) ≫ l) ≫ f = w from rfl) (Category.id_comp g) hh
  exact hp.trans (chart_action b i r w hh (by unfold w; simp only [Category.assoc]))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

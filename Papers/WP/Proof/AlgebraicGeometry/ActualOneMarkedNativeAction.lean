import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedCoordinateAction

/-! Read the original normalized frame on a geometric point compared via a marked cubic. -/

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

variable (b : Bool) (i : Fin 1) {S : Type} [CommRing S] {C D : S}
local notation "A" => coeffA b
local notation "B" => coeffB b
local notation "R" => Polynomial ℂ
local notation "σ" => mark (R) (A) (B)
local notation "j" => infinityOpen (R) (A) (B)

set_option maxHeartbeats 71000 in
-- Compose the open immersion identifying the native frame and the affine comparison.
theorem native_action {v : projectiveCurve S C D ⟶ projectiveCurve (R) (A) (B)} {u : S}
    (r : Reads v u) {g : aff S ⟶ X₁} (hv : mark S C D ≫ v = g ≫ σ)
    (w : aff (normalizedChartRing S C D 1) ⟶ (normalized b).family.prestable.curve)
    (hw : infinityOpen S C D ≫ v = w)
    (h' : infinityMark S C D ≫ w = g ≫ (normalized b).family.prestable.marks i) :
    let η := infinityAugmentation S C D
    let s : unit (aff S) ⟶ conormal (sectionMap η) := (parameterIso S C D).inv
    (framePullback g (nativeFrame b i)).hom ≫
      conormalMap ((normalized b).family.prestable.marks i) (sectionMap η)
        w g h' =
    Scalars.multiply (aff S) ((Scheme.ΓSpecIso (CommRingCat.of S)).inv u) ≫ s := by
  obtain ⟨t, h, hf, hx⟩ := r.lift hv
  exact coordinate_action (normalized b).family i (j)
    (infinity_factor (R) (A) (B)) t g h u hx w (hf.trans hw) h'

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

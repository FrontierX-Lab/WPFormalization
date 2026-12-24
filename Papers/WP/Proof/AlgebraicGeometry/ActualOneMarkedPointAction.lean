import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkedNativeAction
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedCartesianRestriction

/-! The same transformation rule after the extra Cartesian identity in the presentation. -/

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

abbrev idFamily (a : Bool) := cartesianStableFamily (normalized a).family (𝟙 X₁)

local notation "F" => idFamily b
local notation "τ" => sectionMap (infinityAugmentation S C D)
local notation "j" => infinityOpen S C D

set_option maxHeartbeats 145000 in
-- Compare the conormal maps through the Cartesian identity on the presentation.
theorem chart_action {v : projectiveCurve S C D ⟶ projectiveCurve (R) (A) (B)} {u : S}
    (r : Reads v u) {g : aff S ⟶ X₁}
    (f : aff (normalizedChartRing S C D 1) ⟶ (F).prestable.curve)
    (h : (τ) ≫ f = g ≫ (F).prestable.marks i)
    (hf : f ≫ pullback.fst (normalized b).family.prestable.projection
      (𝟙 X₁) = (j) ≫ v) :
    let η := infinityAugmentation S C D
    let s : unit (aff S) ⟶ conormal (sectionMap η) := (parameterIso S C D).inv
    (framePullback g (frame b i)).hom ≫
        conormalMap ((F).prestable.marks i) (sectionMap η) f g h =
      Scalars.multiply (aff S) ((Scheme.ΓSpecIso (CommRingCat.of S)).inv u) ≫ s := by
  have h₀ : (F).prestable.marks i ≫ pullback.fst (normalized b).family.prestable.projection
      (𝟙 X₁) = 𝟙 X₁ ≫
      (normalized b).family.prestable.marks i :=
    cartesianMarks_fst _ _ _ (normalized b).family.prestable.section_eq i
  let w := f ≫ pullback.fst (normalized b).family.prestable.projection (𝟙 X₁)
  have hw : (τ) ≫ w = g ≫
      (normalized b).family.prestable.marks i := by
    unfold w
    rw [← Category.assoc, h, Category.assoc, h₀, Category.id_comp]
  have hv : mark S C D ≫ v = g ≫ mark (R) (A) (B) := by
    have hf' : (τ) ≫ (j) ≫ v = g ≫
      (normalized b).family.prestable.marks i := (congrArg ((τ) ≫ ·) hf.symm).trans hw
    rw [← Category.assoc, show (τ) ≫ (j) = _ from infinity_factor S C D] at hf'
    exact hf'
  exact (identity_apply (normalized b).family i (nativeFrame b i) (τ) f g h w rfl hw).trans
    (native_action b i r hv w hf.symm hw)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

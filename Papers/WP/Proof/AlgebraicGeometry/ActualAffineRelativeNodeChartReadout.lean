import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeNodeChartMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodalMarkNormalization
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! The original affine geometric node diagram determines its arena
of scalar maps and actual ordered adjunction module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R C B : Type} [CommRing R] [CommRing C] [CommRing B] [Algebra R B]

private abbrev A (a : C) := NodeTensor.CoordinateRing C a
local instance affineRelativeNodeReadoutRing (a : C) : CommRing (A a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing C a))

/-- Read the two actual étale affine maps against the original ground map. -/
def actualAffineRelativeNodeChartMapsOfSpec (a : C)
    (v : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of R)) [Etale v]
    (n : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of (A a))) [Etale n]
    (h : n ≫ relativeAffineNodeProjection a ≫ v =
      Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    ActualAffineRelativeNodeChartMaps R C B := by
  let c := Spec.preimage v
  let d := Spec.preimage n
  let e := CommRingCat.ofHom (algebraMap C (A a))
  have hc : RingHom.Etale c.hom := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (by rw [Spec.map_preimage]; infer_instance)
  have hd : RingHom.Etale d.hom := (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    (by rw [Spec.map_preimage]; infer_instance)
  have hGround : c ≫ (e ≫ d) = CommRingCat.ofHom (algebraMap R B) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc]
    exact h
  exact ⟨a, c.hom, d.hom, hc, hd, congrArg CommRingCat.Hom.hom hGround⟩

/-- The actual affine node adjunction module on its original étale chart. -/
def actualEtaleNodeAdjunctionAffineModule (c : ActualAffineRelativeNodeChartMaps R C B) :
    ModuleCat B := by
  letI : Algebra (A c.smoothing) B := c.coordinate.toAlgebra
  letI := actualUniversalNodeNativeAdjunctionModule C c.smoothing
  exact ModuleCat.of B (B ⊗[A c.smoothing] actualUniversalNodeNativeAdjunction C c.smoothing)

/-- The ordered adjunction frame is an isomorphism of the original cover modules. -/
def actualEtaleNodeAdjunctionAffineFrame (c : ActualAffineRelativeNodeChartMaps R C B) :
    ModuleCat.of B B ≅ actualEtaleNodeAdjunctionAffineModule c := by
  letI : Algebra (A c.smoothing) B := c.coordinate.toAlgebra
  letI := actualUniversalNodeNativeAdjunctionModule C c.smoothing
  exact (actualEtaleNodeAdjunctionFrame C c.smoothing B).toModuleIso

end WP.AlgebraicGeometry.UniversalSmoothing

import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedIdealProjNodalChart
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedEtaleNodeExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeNodalMarkNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjFlatChartGeometry

/-! Flat source charts of the original global projectivization from its actual standard node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (U : X.affineOpens) (f : X ⟶ Y)

private abbrev R := Γ(X, U.val)

variable {B : Type} [CommRing B] (u w : B)
local instance actualNodalFlatChartOriginalRing : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

variable (T : Type) [CommRing T] [Algebra B T] [Algebra (R U) T] [Module.Flat (R U) T]
  [Algebra (OriginalRing u w) T] [Module.Flat (OriginalRing u w) T]

private abbrev n : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (OriginalRing u w)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (OriginalRing u w) T))
private abbrev pT : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B T))
private abbrev a : Spec (CommRingCat.of T) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (R U) T)) ≫ U.property.fromSpec
private abbrev c := actualIdealDualRelativeProj_toBase I

/-- A common original affine marked node chart supplies a flat source chart
through every specified lift to the original global ideal-dual projectivization. -/
theorem actualIdealDualRelativeProj_nodalFlatChartAt
    (v : Spec (CommRingCat.of B) ⟶ Y) [Flat v] [Etale (n u w T)]
    (hK : n u w T ≫ relativeAffineNodeProjection (u * w) = pT (B := B) T)
    (hBase : a U T ≫ f = pT (B := B) T ≫ v)
    (hI : (I.ideal U).map (algebraMap (R U) T) = extendedMarkedNodeIdeal u w T)
    (x : actualIdealDualRelativeProj I) (z : Spec (CommRingCat.of T)) (hz : a U T z = c I x) :
    ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj I) (q : Q),
      j q = x ∧ Flat j ∧ Flat (j ≫ c I ≫ f) := by
  let k := expandedEtaleChart_toOriginal u w (n u w T)
  let p := expandedEtaleChart_projection u w (n u w T)
  obtain ⟨j, hCart⟩ := actualIdealDualRelativeProj_nodalChart_isPullback I U u w T hI
  have hp : k ≫ pT (B := B) T = p := by
    change pullback.snd (contraction u w) (n u w T) ≫ pT (B := B) T =
      pullback.fst (contraction u w) (n u w T) ≫ contraction u w ≫ relativeAffineNodeProjection (u * w)
    rw [← hK, ← Category.assoc, ← Category.assoc, pullback.condition]
  have hflat : Flat (k ≫ a U T ≫ f) := by
    rw [hBase, ← Category.assoc, hp]
    let : Flat p := expandedEtaleChart_projection_flat u w (n u w T)
    infer_instance
  have ha₀ : Flat (Spec.map (CommRingCat.ofHom (algebraMap (R U) T))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  let : Flat (Spec.map (CommRingCat.ofHom (algebraMap (R U) T))) := ha₀
  let : Flat (a U T) := inferInstanceAs
    (Flat (Spec.map (CommRingCat.ofHom (algebraMap (R U) T)) ≫ U.property.fromSpec))
  obtain ⟨q, hq, hj, hjf⟩ := actualFlatCartesianChart_of_pointLift j k (c I) (a U T) f hCart x z hz hflat
  exact ⟨_, j, q, hq, hj, hjf⟩

end WP.AlgebraicGeometry.MarkedCurves

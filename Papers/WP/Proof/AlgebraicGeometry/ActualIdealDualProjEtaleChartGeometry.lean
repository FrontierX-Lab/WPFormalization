import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjNodalFlatChartGeometry

/-! Cartesian étale geometry of the actual expansion at a standard node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualNodalEtaleChartOriginalRing {B : Type} [CommRing B] (u w : B) : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

/-- A literal expanded node chart retains the two étale legs, its true
coefficient base, and a specified lift of the original point. -/
structure ActualExpandedNodalChart {E Y : Scheme.{0}} (f : E ⟶ Y) (x : E) where
  B : CommRingCat.{0}
  u : B
  w : B
  A : Scheme.{0}
  e : A ⟶ Spec (CommRingCat.of (OriginalRing u w))
  [eEtale : Etale e]
  v : Spec B ⟶ Y
  [vEtale : Etale v]
  j : expandedEtaleChart u w e ⟶ E
  [jEtale : Etale j]
  point : expandedEtaleChart u w e
  point_eq : j point = x
  projection_eq : j ≫ f = expandedEtaleChart_projection u w e ≫ v

/-- The lifted chart also retains the actual Cartesian contraction, its
original affine node ground map and the two base coefficients. -/
structure ActualExpandedNodalContractionChart {E X Y : Scheme.{0}}
    (c : E ⟶ X) (f : X ⟶ Y) (x : E) extends ActualExpandedNodalChart (c ≫ f) x where
  [originalAffine : IsAffine A]
  original : A ⟶ X
  [originalEtale : Etale original]
  ground : A ⟶ Spec B
  contraction_pullback : IsPullback j (expandedEtaleChart_toOriginal u w e) c original
  original_ground : original ≫ f = ground ≫ v
  node_ground : e ≫ relativeAffineNodeProjection (u * w) = ground

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData) (U : X.affineOpens) (f : X ⟶ Y)

private abbrev R := Γ(X, U.val)

variable {B : Type} [CommRing B] (u w : B) (T : Type) [CommRing T] [Algebra B T]
  [Algebra (R U) T] [Algebra.Etale (R U) T]
  [Algebra (OriginalRing u w) T] [Module.Flat (OriginalRing u w) T]

private abbrev n : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (OriginalRing u w)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (OriginalRing u w) T))
private abbrev pT : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom (algebraMap B T))
private abbrev a : Spec (CommRingCat.of T) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap (R U) T)) ≫ U.property.fromSpec
private abbrev c := actualIdealDualRelativeProj_toBase I

/-- The common original affine marked node chart supplies an actual étale
chart of the expanded curve together with its original ground projection. -/
theorem actualIdealDualRelativeProj_nodalEtaleContractionChartAt
    (v : Spec (CommRingCat.of B) ⟶ Y) [Etale v] [Etale (n u w T)]
    (hK : n u w T ≫ relativeAffineNodeProjection (u * w) = pT (B := B) T)
    (hBase : a U T ≫ f = pT (B := B) T ≫ v)
    (hI : (I.ideal U).map (algebraMap (R U) T) = extendedMarkedNodeIdeal u w T)
    (x : actualIdealDualRelativeProj I) (z : Spec (CommRingCat.of T)) (hz : a U T z = c I x) :
    Nonempty (ActualExpandedNodalContractionChart (c I) f x) := by
  let k := expandedEtaleChart_toOriginal u w (n u w T)
  let p := expandedEtaleChart_projection u w (n u w T)
  obtain ⟨j, hCart⟩ := actualIdealDualRelativeProj_nodalChart_isPullback I U u w T hI
  have hp : k ≫ pT (B := B) T = p := by
    change pullback.snd (contraction u w) (n u w T) ≫ pT (B := B) T =
      pullback.fst (contraction u w) (n u w T) ≫ contraction u w ≫ relativeAffineNodeProjection (u * w)
    rw [← hK, ← Category.assoc, ← Category.assoc, pullback.condition]
  let : Etale (Spec.map (CommRingCat.ofHom (algebraMap (R U) T))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
  let : Etale (a U T) := inferInstanceAs
    (Etale (Spec.map (CommRingCat.ofHom (algebraMap (R U) T)) ≫ U.property.fromSpec))
  obtain ⟨y, hy, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := c I) (g := a U T) x z hz.symm
  let q := hCart.isoPullback.inv y
  have hq : j q = x := by
    change (hCart.isoPullback.inv ≫ j) y = _
    rw [hCart.isoPullback_inv_fst]
    exact hy
  have hj : Etale j := MorphismProperty.of_isPullback (P := @Etale) hCart.flip inferInstance
  have hπ : j ≫ c I ≫ f = p ≫ v := by
    rw [← Category.assoc, hCart.w, Category.assoc, hBase, ← Category.assoc, hp]
  exact ⟨{
    B := CommRingCat.of B
    u := u
    w := w
    A := Spec (CommRingCat.of T)
    e := n u w T
    v := v
    j := j
    jEtale := hj
    point := q
    point_eq := hq
    projection_eq := hπ
    original := a U T
    ground := pT (B := B) T
    contraction_pullback := hCart
    original_ground := hBase
    node_ground := hK
  }⟩


/-- The common original affine marked node chart supplies an actual étale
chart of the expanded curve together with its original ground projection. -/
theorem actualIdealDualRelativeProj_nodalEtaleChartAt
    (v : Spec (CommRingCat.of B) ⟶ Y) [Etale v] [Etale (n u w T)]
    (hK : n u w T ≫ relativeAffineNodeProjection (u * w) = pT (B := B) T)
    (hBase : a U T ≫ f = pT (B := B) T ≫ v)
    (hI : (I.ideal U).map (algebraMap (R U) T) = extendedMarkedNodeIdeal u w T)
    (x : actualIdealDualRelativeProj I) (z : Spec (CommRingCat.of T)) (hz : a U T z = c I x) :
    Nonempty (ActualExpandedNodalChart (c I ≫ f) x) := by
  obtain ⟨d⟩ := actualIdealDualRelativeProj_nodalEtaleContractionChartAt I U f u w T v hK hBase hI x z hz
  exact ⟨d.toActualExpandedNodalChart⟩

end WP.AlgebraicGeometry.MarkedCurves

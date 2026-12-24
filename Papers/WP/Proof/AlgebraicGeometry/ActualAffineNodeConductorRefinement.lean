import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularEtaleOrigin

/-! Any original common étale node chart has an actual common affine
étale refinement over any prescribed original affine neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
  {A : Type} [CommRing A] (i : Spec (CommRingCat.of A) ⟶ X)

/-- The literal two affine étale maps of an original common étale node
chart, retaining the exact point and ground equations. -/
structure ActualAffineNodeConductorChart (x : X) where
  T : Type
  [chartRing : CommRing T]
  [chartCurveAlgebra : Algebra A T]
  [chartCurveEtale : Algebra.Etale A T]
  [chartNodeAlgebra : Algebra (CoordinateRing K) T]
  [chartNodeEtale : Algebra.Etale (CoordinateRing K) T]
  point : Spec (CommRingCat.of T)
  point_curve : (Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ i) point = x
  point_origin :
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) T))) point = nodeOrigin K
  ground_square :
    (Spec.map (CommRingCat.ofHom (algebraMap A T)) ≫ i) ≫ q =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) T)) ≫ nodeGround K

attribute [instance] ActualAffineNodeConductorChart.chartRing
  ActualAffineNodeConductorChart.chartCurveAlgebra ActualAffineNodeConductorChart.chartCurveEtale
  ActualAffineNodeConductorChart.chartNodeAlgebra ActualAffineNodeConductorChart.chartNodeEtale

set_option maxHeartbeats 1850000 in
-- Restrict the actual common chart before reading both ring maps through the affine equivalence.
/-- Any original nodal point with a genuine chart has a common affine
étale chart over the prescribed actual affine neighbourhood. -/
theorem actualAffineNodeConductorChart_exists [IsOpenImmersion i] {x : X}
    (c : NodeNeighbourhood q x) (hx : x ∈ Set.range i) :
    Nonempty (ActualAffineNodeConductorChart q i x) := by
  let _ : Etale c.toCurve := c.curveEtale
  let _ : Etale c.toNode := c.nodeEtale
  let O := c.toCurve ⁻¹ᵁ i.opensRange
  have hxO : c.point ∈ O := by
    change c.toCurve c.point ∈ Set.range i
    rwa [c.curve_point]
  obtain ⟨V, hV, hpoint, hVO⟩ := exists_isAffineOpen_mem_and_subset hxO
  let T := Γ(c.U, V)
  let v := hV.fromSpec
  let a := v ≫ c.toCurve
  let b := v ≫ c.toNode
  have hSub : Set.range a ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    have h : v t ∈ Set.range hV.fromSpec := ⟨t, rfl⟩
    rw [hV.range_fromSpec] at h
    exact hVO h
  let a' := IsOpenImmersion.lift i a hSub
  have ha' : a' ≫ i = a := IsOpenImmersion.lift_fac i a hSub
  let _ : Etale (a' ≫ i) := ha'.symm ▸ inferInstanceAs (Etale (v ≫ c.toCurve))
  let _ : Etale a' := Etale.of_comp a' i
  let α : CommRingCat.of A ⟶ T := Spec.preimage a'
  let β : CommRingCat.of (CoordinateRing K) ⟶ T := Spec.preimage b
  let AAlg : Algebra A T := α.hom.toAlgebra
  let NAlg : Algebra (CoordinateRing K) T := β.hom.toAlgebra
  have hα : Spec.map (CommRingCat.ofHom (algebraMap A T)) = a' := Spec.map_preimage _
  have hβ : Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) T)) = b :=
    Spec.map_preimage _
  have hαEt : Etale (Spec.map α) := hα ▸ inferInstanceAs (Etale a')
  have hβEt : Etale (Spec.map β) := hβ ▸ inferInstanceAs (Etale (v ≫ c.toNode))
  let _ : Algebra.Etale A T := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hαEt
  let _ : Algebra.Etale (CoordinateRing K) T := (HasRingHomProperty.Spec_iff (P := @Etale)).mp hβEt
  have hMem : c.point ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  obtain ⟨y, hy⟩ := hMem
  refine ⟨{ T := T, point := y, point_curve := ?_, point_origin := ?_, ground_square := ?_ }⟩
  · rw [hα, ha']
    change c.toCurve (v y) = x
    rw [hy, c.curve_point]
  · rw [hβ]
    change c.toNode (v y) = nodeOrigin K
    rw [hy, c.origin_point]
  · rw [hα, ha', hβ]
    change (v ≫ c.toCurve) ≫ q = (v ≫ c.toNode) ≫ nodeGround K
    rw [Category.assoc, Category.assoc, c.ground_square]

end WP.AlgebraicGeometry.MarkedCurves

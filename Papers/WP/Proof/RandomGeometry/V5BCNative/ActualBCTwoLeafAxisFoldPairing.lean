import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafFoldBoundary

/-! The four genuine crossings pair via the literal original leaf
holonomies. The two clipped fundamental arcs therefore have the
same endpoint under the original fold map. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.V5.Brownian.BC.Geometry GraftDeterministic
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

private theorem bc_hyperbolic_axis_maps_conjugate (M N P : SL(2, ℝ))
    (hM : 2 < |Matrix.trace M.val|) (hN : 2 < |Matrix.trace N.val|)
    (h : N = P * M * P⁻¹) :
    MapsTo (fun z : ℍ => P • z) (range (hyperbolicAxis M hM)) (range (hyperbolicAxis N hN)) := by
  intro z hz
  apply (hyperbolic_minimum_iff N hN (P • z)).mp
  rw [h,conjugate_displacement,inv_smul_smul,translationLength_conjugate]
  exact (hyperbolic_minimum_iff M hM z).mpr hz

private theorem bc_relative_wall_fold_forward {c : Code} (D : DevelopingAtlas c)
    (v w : Vertex c) :
    MapsTo (fun z : ℍ => ((D.chart v)⁻¹ * foldGenerator D w * D.chart v) • z)
      (bcRelativeChartWall D v w 2) (bcRelativeChartWall D v w 1) := by
  rintro _ ⟨s,rfl⟩
  refine ⟨-s,?_⟩
  change ((D.chart v)⁻¹ * D.chart w) • sidePoint 1 (-s) =
    ((D.chart v)⁻¹ * foldGenerator D w * D.chart v) •
      (((D.chart v)⁻¹ * D.chart w) • sidePoint 2 s)
  rw [←leafTranslation_seam (-s),neg_neg,←mul_smul,←mul_smul,foldGenerator]
  congr 1
  group

private theorem bc_relative_wall_fold_backward {c : Code} (D : DevelopingAtlas c)
    (v w : Vertex c) :
    MapsTo (fun z : ℍ => ((D.chart v)⁻¹ * foldGenerator D w * D.chart v)⁻¹ • z)
      (bcRelativeChartWall D v w 1) (bcRelativeChartWall D v w 2) := by
  rintro _ ⟨s,rfl⟩
  refine ⟨-s,?_⟩
  change ((D.chart v)⁻¹ * D.chart w) • sidePoint 2 (-s) =
    ((D.chart v)⁻¹ * foldGenerator D w * D.chart v)⁻¹ •
      (((D.chart v)⁻¹ * D.chart w) • sidePoint 1 s)
  rw [←leafTranslation_seam s,←mul_smul,←mul_smul,foldGenerator]
  congr 1
  group

/-- The true endpoints of the two lifted chamber arcs match by the
same leaf fold elements used in the exact trace and length formulas. -/
theorem actual_bc_two_leaf_axis_crossing_pairs (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell) (D : DevelopingAtlas (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let v := addressVertex (.inl t) [] (by rfl)
    let vL := addressVertex (.inl t) [false] (by rfl)
    let vR := addressVertex (.inl t) [true] (by rfl)
    let A := bcChildFoldSL 1 (Real.log (vertexLambdas (.inl t) v 2))
    let B := bcChildFoldSL 2 (-Real.log (vertexLambdas (.inl t) v 1))
    ∀ (hAB : 2 < |Matrix.trace (A*B : SL(2, ℝ)).val|)
      (hBA : 2 < |Matrix.trace (B*A : SL(2, ℝ)).val|),
    let I := range (hyperbolicAxis (A*B) hAB)
    let O := range (hyperbolicAxis (B*A) hBA)
    MapsTo (fun z : ℍ => A⁻¹ • z)
      (I ∩ bcRelativeChartWall D v vL 1) (O ∩ bcRelativeChartWall D v vL 2) ∧
    MapsTo (fun z : ℍ => B • z)
      (I ∩ bcRelativeChartWall D v vR 2) (O ∩ bcRelativeChartWall D v vR 1) := by
  intro t v vL vR A B hAB hBA I O
  obtain ⟨_,hA,hB⟩ := actual_bc_two_leaf_fold_matrices p hp D
  change q A = (D.chart v)⁻¹ * foldGenerator D vL * D.chart v at hA
  change q B = (D.chart v)⁻¹ * foldGenerator D vR * D.chart v at hB
  have hAL : q A⁻¹ = ((D.chart v)⁻¹ * foldGenerator D vL * D.chart v)⁻¹ := by
    rw [map_inv,hA]
  have hMapA : MapsTo (fun z : ℍ => A⁻¹ • z) I O := by
    apply bc_hyperbolic_axis_maps_conjugate _ _ _ hAB hBA
    group
  have hMapB : MapsTo (fun z : ℍ => B • z) I O := by
    apply bc_hyperbolic_axis_maps_conjugate _ _ _ hAB hBA
    group
  constructor
  · exact fun z hz => ⟨hMapA hz.1,by
      change (QuotientGroup.mk A⁻¹ : PSL2) • z ∈ _
      rw [show (QuotientGroup.mk A⁻¹ : PSL2) = _ from hAL]
      exact bc_relative_wall_fold_backward D v vL hz.2⟩
  · exact fun z hz => ⟨hMapB hz.1,by
      change (QuotientGroup.mk B : PSL2) • z ∈ _
      rw [show (QuotientGroup.mk B : PSL2) = _ from hB]
      exact bc_relative_wall_fold_forward D v vR hz.2⟩

end WP.V5.Brownian.BC.FiniteForestGeometry

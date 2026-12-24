import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFramedLinePositiveCoverFromZeroSections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryBaseProj

/-! The actual logarithmic section ring of the original geometric
stable family has its affine positive cover from the literal
normalized module sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev G := F.prestable.geometricFibres K (𝟙 (Spec (CommRingCat.of K)))

local instance properProjection : IsProper (q F) := F.prestable.proper

omit [IsAlgClosed K] [CharZero K] in
private theorem totalSeparated : (X F).IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (q F)]
  infer_instance

omit [IsAlgClosed K] [CharZero K] in
private theorem totalNoetherian : IsNoetherian (X F) := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let _ := QuasiCompact.compactSpace_of_compactSpace (q F)
  exact ⟨⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem totalReduced : IsReduced (X F) := by
  let _ : Flat (q F) := F.prestable.flat
  let _ : GeometricallyReduced (q F) := F.prestable.reduced
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (q F)

omit [IsAlgClosed K] [CharZero K] in
/-- The geometric family over an algebraically closed field is
already genuinely nodal on its original total curve. -/
theorem actualStableGeometricFamily_atWorstNodal : AtWorstNodal (q F) := by
  let p := pullback.fst (q F) (𝟙 (Spec (CommRingCat.of K)))
  let E := asIso p
  have h : E.hom ≫ q F = pullback.snd (q F) (𝟙 _) := by
    change p ≫ q F = _
    rw [pullback.condition, Category.comp_id]
  exact atWorstNodal_transport E _ h (G F).nodal

omit [IsAlgClosed K] [CharZero K] in
/-- The original total scheme over a geometric field has dimension one. -/
theorem actualStableGeometricFamily_dimension : topologicalKrullDim (X F) = 1 := by
  let p := pullback.fst (q F) (𝟙 (Spec (CommRingCat.of K)))
  exact (IsHomeomorph.topologicalKrullDim_eq _ p.homeomorph.isHomeomorph).symm.trans
    (G F).dimension

/-- The genuine geometric logarithmic family has the finite-frame
affine positive cover from sections on its actual normalized components. -/
theorem actualStableGeometricLogarithmicProj_affinePositiveCover_of_normalizedZeroSections
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)
    {m : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent (X F))
    (h : let _ := totalReduced F
         let _ := totalNoetherian F
         ActualNormalizedFramedModuleHasZeroSections (q F) e
           (actualStableCanonicalLogarithmicLine_arbitraryBase F)) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  let _ := totalReduced F
  let _ := totalNoetherian F
  let _ := totalSeparated F
  let O (i : Fin A.size) := (A.opens i).val
  have hO (i : Fin A.size) : IsAffineOpen ((⊤ : (X F).Opens) ⊓ O i) := by
    rw [top_inf_eq]
    exact (A.opens i).property
  have hOverlap (i j : Fin A.size) : IsAffineOpen ((⊤ : (X F).Opens) ⊓ (O i ⊓ O j)) := by
    rw [top_inf_eq]
    exact (A.opens i).property.inf (A.opens j).property
  intro x
  obtain ⟨d, hd, s, hx, hs⟩ := actualNodalFramedLine_affinePositiveCover_of_normalizedZeroSections
    (q F) (actualStableGeometricFamily_atWorstNodal F)
    (le_of_eq (actualStableGeometricFamily_dimension F)) e
    (actualStableCanonicalLogarithmicLine_arbitraryBase F) O A.frame A.covers hO hOverlap h x
  exact ⟨d, hd, s, hs, hx⟩

end WP.AlgebraicGeometry.MarkedCurves

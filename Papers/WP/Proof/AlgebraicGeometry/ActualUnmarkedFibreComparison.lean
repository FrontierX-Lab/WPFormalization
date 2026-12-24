import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedNormalizedStabilityComparison

/-! Comparison of both geometric fibres, independent of their affine presentations. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K]
    {X Y U V : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))

/-- The genus, node condition and normalized branch comparison on each pair of
presentations of a geometric source and its image, over the same field. -/
def ActualUnmarkedFibreComparison : Prop :=
  ∀ {A B : Scheme.{0}} [IsNoetherian A] [IsNoetherian B] [IsReduced A] [IsReduced B]
    (a : A ⟶ Spec (CommRingCat.of K)) (b : B ⟶ Spec (CommRingCat.of K))
    [IsProper a] [IsProper b] [ConnectedSpace ↥B]
    (i : A ≅ X) (j : Y ≅ B), i.hom ≫ p = a → j.hom ≫ b = q →
    AtWorstNodal a → topologicalKrullDim A ≤ 1 → topologicalKrullDim B ≤ 1 →
    ∀ {m n : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent A)
      (f : Fin (n + 1) ≃ IrreducibleComponent B),
      AtWorstNodal b ∧ Module.finrank K (nativeStructureCohomology b 1) =
        Module.finrank K (nativeStructureCohomology a 1) ∧
        ActualUnmarkedNormalizedStabilityComparison a b e f

variable (r : U ⟶ Spec (CommRingCat.of K)) (t : V ⟶ Spec (CommRingCat.of K))

/-- Reindex both fibres independently, retaining the projections to the field. -/
theorem actualUnmarkedFibreComparison_of_isos (u : U ≅ X) (v : Y ≅ V)
    (hu : u.hom ≫ p = r) (hv : v.hom ≫ t = q) (H : ActualUnmarkedFibreComparison p q) :
    ActualUnmarkedFibreComparison r t := by
  intro A B _ _ _ _ a b _ _ _ i j hi hj ha hA hB m n e f
  refine H a b (i ≪≫ u) (v ≪≫ j) ?_ ?_ ha hA hB e f
  · change (i.hom ≫ u.hom) ≫ p = a
    rw [Category.assoc, hu, hi]
  · change (v.hom ≫ j.hom) ≫ b = q
    rw [Category.assoc, hj, hv]

/-- Read the three conclusions simultaneously on the original fibres. -/
theorem ActualUnmarkedFibreComparison.on_original
    [IsNoetherian X] [IsNoetherian Y] [IsReduced X] [IsReduced Y]
    [IsProper p] [IsProper q] [ConnectedSpace ↥Y]
    (H : ActualUnmarkedFibreComparison p q) (hp : AtWorstNodal p)
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    {m n : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent X)
    (f : Fin (n + 1) ≃ IrreducibleComponent Y) :
    AtWorstNodal q ∧ Module.finrank K (nativeStructureCohomology q 1) =
      Module.finrank K (nativeStructureCohomology p 1) ∧
      ActualUnmarkedNormalizedStabilityComparison p q e f :=
  H p q (Iso.refl X) (Iso.refl Y) (Category.id_comp p) (Category.id_comp q) hp hX hY e f

end WP.AlgebraicGeometry.MarkedCurves

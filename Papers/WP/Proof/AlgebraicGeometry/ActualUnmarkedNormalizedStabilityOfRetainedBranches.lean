import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedNormalizedStabilityComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualOneMarkNormalizedCanonicalDegreeDichotomy

/-! Each retained normalized component of the original one-marked curve keeps
its numerical stability after contraction of the marked rational bridge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
  [PreconnectedSpace ↥X]
  (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))
  [IsProper p] [IsProper q] {n : ℕ}
  (e : Fin (n + 1 + 1) ≃ IrreducibleComponent X) (e' : Fin (n + 1) ≃ IrreducibleComponent Y)
  (j : Fin (n + 1 + 1)) (s : Fin 1 → (Spec (CommRingCat.of K) ⟶ X))
  [Finite (MarkedFamilyIso p p s s)]

private abbrev oldBranches (i : Fin (n + 1 + 1)) :=
  originalNormalizedSpecialPoints p e (fun a : Fin 0 => Fin.elim0 a) i

private abbrev newBranches (i : Fin (n + 1)) :=
  originalNormalizedSpecialPoints q e' (fun a : Fin 0 => Fin.elim0 a) i

private abbrev normalizedGround {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of K))
    (V : IrreducibleComponent Z) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent V) ≫
    actualReducedCurveComponentι V ≫ f

set_option maxHeartbeats 2200000 in
-- Read the actual numerical dichotomy on the same retained normalization.
/-- Every retained component is positive once the only possible component
containing the old smooth mark is excluded. -/
theorem actualOneMark_retainedNormalizedCanonicalDegree_positive
    (hs : ∀ a, s a ≫ p = 𝟙 _) (hp : AtWorstNodal p) (hDim : topologicalKrullDim X ≤ 1)
    (hSmooth : SmoothAt p (s 0 (IsLocalRing.closedPoint K)))
    (hMark : s 0 (IsLocalRing.closedPoint K) ∈ (e j).val)
    {g : ℕ} (hRange : 2 < 2 * g) (hGenus : Module.finrank K (nativeStructureCohomology p 1) = g)
    (i : Fin (n + 1)) :
    2 < 2 * Module.finrank K (nativeStructureCohomology
      (normalizedGround p (e (j.succAbove i))) 1) + Nat.card (oldBranches p e (j.succAbove i)) := by
  let k := j.succAbove i
  have hNotMark : s 0 (IsLocalRing.closedPoint K) ∉ (e k).val := by
    intro h
    have hSingular : s 0 (IsLocalRing.closedPoint K) ∈ Set.range (actualNodalSingularι p) :=
      actualDistinctCurveComponents_inter_subset_singular p e k j
        (Fin.succAbove_ne j i) ⟨h, hMark⟩
    rw [actualNodalSingularι_range] at hSingular
    exact hSingular hSmooth
  rcases actualOneMark_normalizedCanonicalDegree_or_twoBranchesWithMark p e k s
    hs hp hDim hSmooth hRange hGenus with hPos | ⟨_, _, hBad⟩
  · change 2 < 2 * Module.finrank K (nativeStructureCohomology
      (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k)) ≫
        actualReducedCurveComponentι (e k) ≫ p) 1) + Nat.card (oldBranches p e k)
    rw [← Category.assoc]
    exact hPos
  · exact (hNotMark hBad).elim

set_option maxHeartbeats 2200000 in
-- Align the original retained indices with the normalized branch count on the output.
/-- The same retained normalization isomorphisms and exact branch counts
used for preservation of genus supply stability of the unmarked contraction. -/
theorem actualUnmarkedNormalizedStabilityComparison_of_retainedBranches
    (hs : ∀ a, s a ≫ p = 𝟙 _) (hp : AtWorstNodal p) (hDim : topologicalKrullDim X ≤ 1)
    (hSmooth : SmoothAt p (s 0 (IsLocalRing.closedPoint K)))
    (hMark : s 0 (IsLocalRing.closedPoint K) ∈ (e j).val)
    {g : ℕ} (hRange : 2 < 2 * g) (hGenus : Module.finrank K (nativeStructureCohomology p 1) = g)
    (E : ∀ i,
      actualIntegralSchemeNormalization (actualReducedCurveComponent (e (j.succAbove i))) ≅
      actualIntegralSchemeNormalization (actualReducedCurveComponent (e' i)))
    (hE : ∀ i, (E i).hom ≫ normalizedGround q (e' i) = normalizedGround p (e (j.succAbove i)))
    (hRetained : ∀ i,
      Nat.card (oldBranches p e (j.succAbove i)) = Nat.card (newBranches q e' i)) :
    ActualUnmarkedNormalizedStabilityComparison p q e e' := by
  intro i
  exact ⟨j.succAbove i,
    actualOneMark_retainedNormalizedCanonicalDegree_positive p e j s
      hs hp hDim hSmooth hMark hRange hGenus i,
    E i, hE i, (hRetained i).le⟩

end WP.AlgebraicGeometry.MarkedCurves

import Papers.WP.Proof.AlgebraicGeometry.ActualBridgeGenusFromRetainedBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualRetainedComponentBranchEquivalence
import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedNormalizedStabilityOfRetainedBranches
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkRetainedNormalizationsFromOpen

/-! Nodality, native genus and numerical stability of the same unmarked contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
    [ConnectedSpace ↥X] [ConnectedSpace ↥Y]
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))
    [IsProper p] [IsProper q] {n : ℕ}
    (e : Fin (n + 1 + 1) ≃ IrreducibleComponent X)
    (j : Fin (n + 1 + 1)) (s : Fin 1 → (Spec (CommRingCat.of K) ⟶ X))
    [Finite (MarkedFamilyIso p p s s)]

private abbrev down {C : Scheme.{0}} (Z : IrreducibleComponent C) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent Z) ≫
    actualReducedCurveComponentι Z

private abbrev noMarks (K : Type) [Field K] (C : Scheme.{0}) :
    Fin 0 → (Spec (CommRingCat.of K) ⟶ C) := Fin.elim0

/-- An open chart on the source away from the contracted fibre gives either a
smooth chart or a common étale node chart on the target. At the contracted point,
the actual chart centred at the node origin also proves nonsmoothness. -/
private theorem nodalImageAndSingularPoint {L : Type} [Field L] {A B : Scheme.{0}}
    (f : A ⟶ Spec (CommRingCat.of L)) (g : B ⟶ Spec (CommRingCat.of L))
    [LocallyOfFiniteType g] (b : A ⟶ B) [Surjective b] (hb : b ≫ g = f)
    (hf : AtWorstNodal f) (z : B) (hn : Nonempty (NodeNeighbourhood g z))
    (ho : ∀ x : A, b x ≠ z → ∃ T : A.Opens, x ∈ T ∧ IsOpenImmersion (T.ι ≫ b)) :
    AtWorstNodal g ∧ ¬ SmoothAt g z := by
  constructor
  · intro y
    obtain ⟨x, rfl⟩ := b.surjective y
    by_cases h : b x = z
    · rw [h]
      exact Or.inr hn
    obtain ⟨T, hx, ht⟩ := ho x h
    let _ : IsOpenImmersion (T.ι ≫ b) := ht
    let t : T := ⟨x, hx⟩
    have hOver : (T.ι ≫ b) ≫ g = T.ι ≫ f := by rw [Category.assoc, hb]
    rcases atWorstNodal_openImmersion f T.ι hf t with hs | hnode
    · exact Or.inl (smoothAt_open_image (T.ι ≫ f) g (T.ι ≫ b) hOver hs)
    · obtain ⟨N⟩ := hnode
      exact Or.inr ⟨NodeNeighbourhood.openImage (T.ι ≫ f) g (T.ι ≫ b) hOver N⟩
  · obtain ⟨N⟩ := hn
    let _ : Etale N.toCurve := N.curveEtale
    let _ : Etale N.toNode := N.nodeEtale
    rw [← N.curve_point]
    exact (actualEtaleSplitNodeChart_not_smoothAt_iff g N.toCurve N.toNode
      N.ground_square N.point).mpr N.origin_point

set_option maxHeartbeats 3200000 in
-- The same over-curve squares induce the ground squares and the two divisor point maps.
/-- For the exceptional case of forgetting one mark, use the single node chart at the image of
the marked bridge. Recover the retained normalizations from the open comparison itself. -/
theorem actualOneMarkContraction_genus_and_stability_of_open
    (hs : ∀ i, s i ≫ p = 𝟙 _) (hp : AtWorstNodal p)
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1)
    (hSmooth : SmoothAt p (s 0 (IsLocalRing.closedPoint K)))
    {g : ℕ} (hRange : 2 < 2 * g) (hGenus : Module.finrank K (nativeStructureCohomology p 1) = g)
    (hBad : ¬ 2 < 2 * Module.finrank K
      (nativeStructureCohomology (actualNormalizedComponentGround p e j) 1) +
        Nat.card (originalNormalizedSpecialPoints p e (noMarks K X) j))
    (c : X ⟶ Y) [Surjective c] (hc : c ≫ q = p) (z : Y)
    (hn : Nonempty (NodeNeighbourhood q z))
    (hFibre : ∀ x : X, c x = z ↔ x ∈ (e j).val)
    (hOpen : ∀ x : X, c x ≠ z → ∃ U : X.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ c))
    (hClosed : IsClosed ({z} : Set Y))
    (hw : IsIso (c ∣_ (⟨{z}ᶜ, hClosed.isOpen_compl⟩ : Y.Opens))) :
    AtWorstNodal q ∧ Module.finrank K (nativeStructureCohomology q 1) = g ∧
      ∃ e' : Fin (n + 1) ≃ IrreducibleComponent Y,
        ActualUnmarkedNormalizedStabilityComparison p q e e' := by
  obtain ⟨hq, hz⟩ := nodalImageAndSingularPoint p q c hc hp z hn hOpen
  obtain ⟨e', E, hE⟩ := exists_actualForgetOnlyMarkRetainedNormalizations_fromOpen
    p q hp hq c hc e j z hClosed hz hFibre hw
  obtain ⟨hZero, hTwo, hMark⟩ :=
    (actualOneMark_normalizedCanonicalDegree_or_twoBranchesWithMark
      p e j s hs hp hX hSmooth hRange hGenus).resolve_left hBad
  have hGround (i : Fin (n + 1)) : (E i).hom ≫ actualNormalizedComponentGround q e' i =
      actualNormalizedComponentGround p e (j.succAbove i) := by
    have h : (E i).hom ≫ down (e' i) ≫ q = down (e (j.succAbove i)) ≫ p := by
      rw [← Category.assoc, hE i, Category.assoc, hc]
    simpa only [down, Category.assoc, actualNormalizedComponentGround] using h
  have hCount (i : Fin (n + 1)) :
      Nat.card (originalNormalizedSpecialPoints p e (noMarks K X) (j.succAbove i)) =
      Nat.card (originalNormalizedSpecialPoints q e' (noMarks K Y) i) :=
    Nat.card_congr (actualRetainedComponentBranchEquivalence p q e e' j (j.succAbove i) i
      c hc z hz (fun x => (hFibre x).mp) hOpen (Fin.succAbove_ne j i) (E i) (hE i) hp hq hX hY)
  refine ⟨hq, ?_, e', actualUnmarkedNormalizedStabilityComparison_of_retainedBranches
    p q e e' j s hs hp hX hSmooth hMark hRange hGenus E hGround hCount⟩
  exact (actualRationalBridge_nativeGenus_of_retainedBranches
    p q e e' j (noMarks K X) (noMarks K Y) hp hq hX hY hZero E hGround hTwo hCount).symm.trans
      hGenus

end WP.AlgebraicGeometry.MarkedCurves

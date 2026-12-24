import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedStableLogarithmicDegreeBound
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClopenPowerCover

/-! Removing the original smooth mark can lose positivity only on an
original rational normalized component containing that mark and two branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] [PreconnectedSpace X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))
    (s : Fin 1 → (Spec (CommRingCat.of K) ⟶ X))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev π := actualNormalizationComponentι q e j
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev μ := Sigma.ι (fun k => actualIntegralSchemeNormalization
  (actualReducedCurveComponent (e k))) j ≫ actualReducedCurveComponentNormalizationMap e
private abbrev r := ν e j ≫ i e j ≫ q
private abbrev z := IsLocalRing.closedPoint K
private abbrev s₀ : Fin 0 → (Spec (CommRingCat.of K) ⟶ X) := Fin.elim0
private abbrev carriesMark : Set (Spec (CommRingCat.of K) ⟶ N e j) :=
  {t | t ≫ μ e j = s 0}

omit [PreconnectedSpace ↥X] in
set_option maxRecDepth 3700 in
set_option maxHeartbeats 3700000 in
-- Compare two lifts at the original smooth marked point through the normalization.
private theorem carriesMark_subsingleton (hs : ∀ a, s a ≫ q = 𝟙 _)
    (hSmooth : SmoothAt q (s 0 z)) : (carriesMark e j s).Subsingleton := by
  have hν : μ e j = ν e j ≫ i e j := Sigma.ι_comp_desc _ _
  have hπ : π q e j ≫ f = μ e j :=
    (actualNormalizationComponentι_comp_normalization q e j).trans hν.symm
  have hGround : μ e j ≫ q = r q e j := by rw [hν]; exact Category.assoc _ _ _
  have hsmooth : s 0 z ∉ Set.range (actualNodalSingularι q) := by
    rw [actualNodalSingularι_range]
    exact fun h => h hSmooth
  let _ : IsFinite (ν e j) := actualIntegralSchemeNormalizationMap_finite (i e j ≫ q)
  let _ : LocallyOfFiniteType (r q e j) := inferInstanceAs (LocallyOfFiniteType (ν e j ≫ i e j ≫ q))
  intro a ha b hb
  have ha₀ : a ≫ r q e j = 𝟙 _ := by rw [← hGround, ← Category.assoc, ha, hs]
  have hb₀ : b ≫ r q e j = 𝟙 _ := by rw [← hGround, ← Category.assoc, hb, hs]
  apply ext_of_apply_closedPoint_eq (r q e j) ha₀ hb₀
  apply (π q e j).isOpenEmbedding.injective
  apply actualGenericStalkNormalization_injOn_off_singular q
  · change (π q e j ≫ f) (a z) ∉ Set.range (actualNodalSingularι q)
    rw [hπ, ← Scheme.Hom.comp_apply, ha]
    exact hsmooth
  · change (π q e j ≫ f) (b z) ∉ Set.range (actualNodalSingularι q)
    rw [hπ, ← Scheme.Hom.comp_apply, hb]
    exact hsmooth
  · change (π q e j ≫ f) (a z) = (π q e j ≫ f) (b z)
    rw [hπ, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ha, hb]

set_option maxRecDepth 4300 in
set_option maxHeartbeats 5900000 in
-- Compare the original normalized special divisors before and after dropping the mark.
/-- In the original genus-at-least-two marked fibre, after omitting its
mark each component has positive canonical conductor degree, unless it
is an actual normalized genus-zero component with two original branches
and contains the original marked point. -/
theorem actualOneMark_normalizedCanonicalDegree_or_twoBranchesWithMark
    (hs : ∀ a, s a ≫ q = 𝟙 _) [Finite (MarkedFamilyIso q q s s)]
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (hSmooth : SmoothAt q (s 0 z))
    {g : ℕ} (hRange : 2 < 2 * g) (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g) :
    2 < 2 * Module.finrank K (nativeStructureCohomology (r q e j) 1) +
      Nat.card (originalNormalizedSpecialPoints q e s₀ j) ∨
    (Module.finrank K (nativeStructureCohomology (r q e j) 1) = 0 ∧
      Nat.card (originalNormalizedSpecialPoints q e s₀ j) = 2 ∧ s 0 z ∈ (e j).val) := by
  classical
  let h := Module.finrank K (nativeStructureCohomology (r q e j) 1)
  let A := originalNormalizedSpecialPoints q e s₀ j
  let B := originalNormalizedSpecialPoints q e s j
  let D := carriesMark e j s
  change 2 < 2 * h + Nat.card A ∨ (h = 0 ∧ Nat.card A = 2 ∧ _)
  by_cases hPos : 2 < 2 * h + Nat.card A
  · exact Or.inl hPos
  have hμ : μ e j = ν e j ≫ i e j := Sigma.ι_comp_desc _ _
  have hGround : μ e j ≫ q = r q e j := by rw [hμ]; exact Category.assoc _ _ _
  have hZero : h = 0 := by
    by_contra hn
    have hOne : h = 1 := by omega
    have hs₀ : ∀ a : Fin 0, s₀ a ≫ q = 𝟙 _ := fun a => Fin.elim0 a
    have hOne' : Module.finrank K (nativeStructureCohomology (μ e j ≫ q) 1) = 1 := by
      rw [hGround]
      exact hOne
    obtain ⟨a, ha⟩ := originalNormalizedSpecialPoints_nonempty_of_genus_one q e s₀ hNodal hDim j
      hs₀ (by simpa only [add_zero] using hRange) hGenus hOne'
    let _ : Finite ↥(actualNormalizedComponentSpecialDivisor q e s₀ j hs₀) :=
      actualNormalizedComponentSpecialDivisor_finite q e s₀ j hs₀ hNodal hDim
    have hFinite : Finite A := Finite.of_equiv
      (actualNormalizedComponentSpecialDivisor q e s₀ j hs₀)
      (actualNormalizedComponentSpecialDivisor_pointEquiv q e s₀ j hs₀ hNodal hDim)
    let _ : Finite A := hFinite
    let _ : Nonempty A := ⟨⟨a, ha⟩⟩
    have hA : 0 < Nat.card A := Nat.card_pos
    omega
  have hSet : B = A ∪ D := by
    ext t
    constructor
    · rintro ⟨hOver, ht | ⟨a, ha⟩⟩
      · exact Or.inl ⟨hOver, Or.inl ht⟩
      · exact Or.inr (by rwa [show a = 0 from Subsingleton.elim _ _] at ha)
    · rintro (⟨hOver, ht | ⟨a, _⟩⟩ | hMark)
      · exact ⟨hOver, Or.inl ht⟩
      · exact Fin.elim0 a
      · exact ⟨by rw [← Category.assoc, show t ≫ μ e j = s 0 from hMark, hs], Or.inr ⟨0, hMark⟩⟩
  have hD : D.ncard ≤ 1 := by
    let hSub : D.Subsingleton := carriesMark_subsingleton q e j s hs hSmooth
    exact (Set.ncard_le_one hSub.finite).mpr hSub
  have hCompare : Nat.card B ≤ Nat.card A + D.ncard := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, hSet]
    exact Set.ncard_union_le _ _
  have hBound := actualNormalizedStableLogarithmicDegreeBound q e s j hNodal hDim hs
    (by omega : 2 < 2 * g + 1) hGenus
  change 2 < 2 * h + Nat.card ↥(actualNormalizedComponentSpecialDivisor q e s j hs) at hBound
  have hSize : Nat.card ↥(actualNormalizedComponentSpecialDivisor q e s j hs) = Nat.card B :=
    Nat.card_congr (actualNormalizedComponentSpecialDivisor_pointEquiv q e s j hs hNodal hDim)
  rw [hSize] at hBound
  have hTwo : Nat.card A = 2 := by omega
  have hDpos : 0 < D.ncard := by omega
  obtain ⟨a, ha⟩ : D.Nonempty := (Set.ncard_pos (Set.finite_of_ncard_pos hDpos)).mp hDpos
  have hi : Set.range (i e j) = (e j).val := by
    rw [i, actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  have hsVal : i e j (ν e j (a z)) = s 0 z := by
    have hEval := congrArg (fun t : Spec (CommRingCat.of K) ⟶ X => t z)
      (show a ≫ μ e j = s 0 from ha)
    rw [hμ] at hEval
    exact hEval
  have hPoint : s 0 z ∈ (e j).val := hi ▸ ⟨ν e j (a z), hsVal⟩
  exact Or.inr ⟨hZero, hTwo, hPoint⟩

end WP.AlgebraicGeometry.MarkedCurves

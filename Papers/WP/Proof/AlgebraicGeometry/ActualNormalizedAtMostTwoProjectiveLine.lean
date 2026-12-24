import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroCurveNormalizationClassification
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineThreePointNormalization

/-! Projective coordinates placing at most two genuine normalized
special points among the endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

section PairNormalization

open Polynomial

variable (K : Type) [Field K]

private theorem conductorAffinePoint_injective : Function.Injective (affinePoint K) := by
  let : IsOpenImmersion (lineChartEmbedding K) := lineChartEmbedding_isOpenImmersion K
  intro a b h
  have hc := Spec.map_injective ((cancel_mono (lineChartEmbedding K)).mp h)
  exact (aeval_X a).symm.trans <| (congrArg
    (fun f : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of K => f.hom Polynomial.X) hc).trans
      (aeval_X b)

private theorem conductorAffinePoint_ground (a : K) :
    affinePoint K a ≫ lineStructureMorphism K = 𝟙 _ := by
  change (Spec.map (CommRingCat.ofHom (aeval a).toRingHom) ≫ linePolynomialChart K false) ≫
    lineStructureMorphism K = _
  rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact Polynomial.aeval_C _ c

private abbrev ConductorRationalPoint := Spec (CommRingCat.of K) ⟶ projectiveLine K

private theorem normalizeConductorEndpointPair [Infinite K]
    (p q : ConductorRationalPoint K)
    (hp : p ≫ lineStructureMorphism K = 𝟙 _) (hq : q ≫ lineStructureMorphism K = 𝟙 _)
    (hne : p ≠ q) :
    ∃ E : projectiveLine K ≅ projectiveLine K,
      E.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
        p ≫ E.hom = affinePoint K 0 ∧ q ≫ E.hom = infinityPoint K := by
  have hAvoid := (Set.infinite_univ (α := K)).sdiff
    (Set.Finite.preimage (conductorAffinePoint_injective K).injOn
      ((Set.finite_singleton q).insert p))
  obtain ⟨c, hc⟩ := hAvoid.nonempty
  have hcp : affinePoint K c ≠ p := fun h => hc.2 (by simp [h])
  have hcq : affinePoint K c ≠ q := fun h => hc.2 (by simp [h])
  let s : Fin 3 → (Spec (CommRingCat.of K) ⟶ projectiveLine K) := ![p, affinePoint K c, q]
  have hs (i : Fin 3) : s i ≫ lineStructureMorphism K = 𝟙 _ := by
    fin_cases i
    · exact hp
    · exact conductorAffinePoint_ground K c
    · exact hq
  have hS : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hne hij).elim
      | exact (hne hij.symm).elim
      | exact (hcp hij).elim
      | exact (hcp hij.symm).elim
      | exact (hcq hij).elim
      | exact (hcq hij.symm).elim
  obtain ⟨E, ⟨hGround, hMark⟩, _⟩ := original_projectiveLine_three_point_normalization K s hs hS
  exact ⟨E, hGround, hMark 0, hMark 2⟩

private theorem normalizeAtMostTwo [Infinite K] {Z : Type} [Finite Z]
    (p : Z → ConductorRationalPoint K)
    (hp : ∀ z, p z ≫ lineStructureMorphism K = 𝟙 _) (hZ : Nat.card Z ≤ 2) :
    ∃ E : projectiveLine K ≅ projectiveLine K,
      E.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
      ∀ z, p z ≫ E.hom = affinePoint K 0 ∨ p z ≫ E.hom = infinityPoint K := by
  let R : Set (ConductorRationalPoint K) := {x | x ≫ lineStructureMorphism K = 𝟙 _}
  have hi : R.Infinite := (Set.infinite_range_of_injective
    (conductorAffinePoint_injective K)).mono (by
      rintro _ ⟨c, rfl⟩
      exact conductorAffinePoint_ground K c)
  have hr : Set.range p ⊆ R := by
    rintro _ ⟨z, rfl⟩
    exact hp z
  have hn : (Set.range p).ncard ≤ 2 := by
    rw [← Set.image_univ]
    apply le_trans (Set.ncard_image_le (f := p) (Set.finite_univ))
    rw [Set.ncard_univ]
    exact hZ
  have hc : (Set.range p).encard ≤ 2 := by
    rw [← (Set.finite_range p).cast_ncard_eq]
    exact_mod_cast hn
  obtain ⟨S, hsub, hR, hCard⟩ := Set.exists_superset_subset_encard_eq hr hc
    (by rw [Set.encard_eq_top hi]; exact le_top)
  obtain ⟨a, b, hab, rfl⟩ := Set.encard_eq_two.mp hCard
  obtain ⟨E, hE, ha, hb⟩ := normalizeConductorEndpointPair K a b
    (hR (by simp)) (hR (by simp)) hab
  refine ⟨E, hE, fun z => ?_⟩
  have hz : p z ∈ ({a, b} : Set (ConductorRationalPoint K)) := hsub ⟨z, rfl⟩
  rcases Set.mem_insert_iff.mp hz with h | h
  · exact Or.inl (h ▸ ha)
  · rw [Set.mem_singleton_iff] at h
    exact Or.inr (h ▸ hb)

end PairNormalization

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N (a : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e a))
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev r := ν e j ≫ i e j ≫ q
variable {m : ℕ} (s : Fin m → (Spec (CommRingCat.of K) ⟶ X))
    (hs : ∀ k, s k ≫ q = 𝟙 _)

private abbrev Z := actualNormalizedComponentSpecialDivisor q e s j hs
private abbrev δ := actualNormalizedComponentSpecialDivisorι q e s j hs

set_option maxHeartbeats 2400000 in
-- Normalize the actual finite special divisor, including the empty divisor case.
theorem exists_actualNormalizedAtMostTwoProjectiveLine
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hGenus : Module.finrank K (nativeStructureCohomology (r q e j) 1) = 0)
    (hPoints : Nat.card (originalNormalizedSpecialPoints q e s j) ≤ 2) :
    ∃ E : N e j ≅ projectiveLine K, E.hom ≫ lineStructureMorphism K = r q e j ∧
      Set.range (δ q e j s hs ≫ E.hom) ⊆
        Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K) := by
  classical
  let _ : IsFinite (ν e j) := actualIntegralSchemeNormalizationMap_finite (i e j ≫ q)
  have hRange : Set.range (i e j) ∈ irreducibleComponents X := by
    rw [i, actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    exact (e j).property
  let _ : IsProper (r q e j) := inferInstanceAs (IsProper (ν e j ≫ i e j ≫ q))
  have hN := actualIntegralCurveNormalization_dimension_eq_one (i e j ≫ q)
    (actualNodal_closedComponent_dimension_eq_one q hNodal (i e j) hRange)
  let _ : Module.Finite K (nativeStructureCohomology (r q e j) 1) :=
    actualProperIntegralCurve_nativeH1_finite (r q e j) hN
  have hZero : Subsingleton (nativeStructureCohomology (r q e j) 1) :=
    (Module.finrank_zero_iff (R := K)).mp hGenus
  obtain ⟨A, hA⟩ :=
    exists_actualGenusZeroNodalClosedComponentNormalization_projectiveLineIso q hNodal
      (i e j) hRange hZero
  let _ : IsReduced (Z q e j s hs) := actualNormalizedComponentSpecialDivisor_isReduced q e s j hs
  let _ : Finite ↥(Z q e j s hs) :=
    actualNormalizedComponentSpecialDivisor_finite q e s j hs hNodal hDim
  have hCard : Nat.card ↥(Z q e j s hs) ≤ 2 := by
    rw [Nat.card_congr
      (actualNormalizedComponentSpecialDivisor_pointEquiv q e s j hs hNodal hDim)]
    exact hPoints
  let f := δ q e j s hs ≫ r q e j
  let _ : LocallyOfFiniteType f :=
    inferInstanceAs (LocallyOfFiniteType (δ q e j s hs ≫ r q e j))
  let p (z : Z q e j s hs) := finiteReducedScheme_rationalPoint f z ≫ δ q e j s hs ≫ A.hom
  have hp (z : Z q e j s hs) : p z ≫ lineStructureMorphism K = 𝟙 _ := by
    change (finiteReducedScheme_rationalPoint f z ≫ δ q e j s hs ≫ A.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, hA]
    exact finiteReducedScheme_rationalPoint_ground f z
  obtain ⟨B, hB, hb⟩ := normalizeAtMostTwo K p hp hCard
  refine ⟨A ≪≫ B, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, hB, hA]
  · rintro _ ⟨z, rfl⟩
    let w := IsLocalRing.closedPoint K
    have hz : (δ q e j s hs ≫ (A ≪≫ B).hom) z = (p z ≫ B.hom) w := by
      change B.hom (A.hom (δ q e j s hs z)) =
        B.hom (A.hom (δ q e j s hs (finiteReducedScheme_rationalPoint f z w)))
      rw [finiteReducedScheme_rationalPoint_apply]
    rw [hz]
    rcases hb z with h | h
    · rw [h]
      exact Or.inl ⟨w, rfl⟩
    · rw [h]
      exact Or.inr ⟨w, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves

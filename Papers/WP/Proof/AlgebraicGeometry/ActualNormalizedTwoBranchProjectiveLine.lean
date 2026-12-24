import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroCurveNormalizationClassification
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineThreePointNormalization

/-! A genuine rational normalized component with two original conductor branches can place
its branches at the actual zero and infinity of the original projective line. -/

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

end PairNormalization

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N (a : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e a))
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev r := (ν e j ≫ i e j) ≫ q
private abbrev d := actualNormalizedComponentConductorι q e j
private abbrev noMarks : Fin 0 → (Spec (CommRingCat.of K) ⟶ X) := Fin.elim0

omit [IsAlgClosed K] [CharZero K] [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.IsNoetherian X] [IsProper q] in
private theorem noMarkSections (k : Fin 0) : noMarks (K := K) (X := X) k ≫ q = 𝟙 _ :=
  Fin.elim0 k

private abbrev Z :=
  actualNormalizedComponentSpecialDivisor q e (noMarks (K := K) (X := X)) j (noMarkSections q)
private abbrev δ :=
  actualNormalizedComponentSpecialDivisorι q e (noMarks (K := K) (X := X)) j (noMarkSections q)

omit [IsAlgClosed K] in
private theorem divisorRange : Set.range (δ q e j) = Set.range (d q e j) := by
  rw [δ, actualNormalizedComponentSpecialDivisorι, Scheme.IdealSheafData.range_subschemeι]
  simp only [Scheme.IdealSheafData.coe_support_vanishingIdeal,
    actualNormalizedComponentSpecialLocus, Set.iUnion_of_empty, Set.union_empty]
  rfl

set_option maxHeartbeats 2200000 in
-- Use the original relative genus and finite reduced special divisor on this component.
/-- An original rational normalization with precisely two unmarked special points has an
over-field projective-line identification carrying its literal conductor to `0` and `∞`. -/
theorem exists_actualNormalizedTwoBranchProjectiveLine
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hGenus : Module.finrank K (nativeStructureCohomology (r q e j) 1) = 0)
    (hBranches : Nat.card (originalNormalizedSpecialPoints q e
      (noMarks (K := K) (X := X)) j) = 2) :
    ∃ E : N e j ≅ projectiveLine K,
      E.hom ≫ lineStructureMorphism K = r q e j ∧
      Set.range (d q e j ≫ E.hom) =
        Set.range (affinePoint K 0) ∪ Set.range (infinityPoint K) := by
  classical
  let _ : IsFinite (ν e j) := actualIntegralSchemeNormalizationMap_finite (i e j ≫ q)
  let r₀ := ν e j ≫ i e j ≫ q
  have hr : r q e j = r₀ := Category.assoc _ _ _
  have hRange : Set.range (i e j) ∈ irreducibleComponents X := by
    rw [i, actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    exact (e j).property
  let _ : IsProper r₀ := inferInstanceAs (IsProper (ν e j ≫ i e j ≫ q))
  have hN := actualIntegralCurveNormalization_dimension_eq_one (i e j ≫ q)
    (actualNodal_closedComponent_dimension_eq_one q hNodal (i e j) hRange)
  let _ : Module.Finite K (nativeStructureCohomology r₀ 1) :=
    actualProperIntegralCurve_nativeH1_finite r₀ hN
  have hGenus₀ : Module.finrank K (nativeStructureCohomology r₀ 1) = 0 := by
    rw [← hr]
    exact hGenus
  have hZero : Subsingleton (nativeStructureCohomology r₀ 1) :=
    (Module.finrank_zero_iff (R := K)).mp hGenus₀
  obtain ⟨A, hA₀⟩ :=
    exists_actualGenusZeroNodalClosedComponentNormalization_projectiveLineIso q hNodal
      (i e j) hRange hZero
  have hA : A.hom ≫ lineStructureMorphism K = r q e j := hA₀.trans hr.symm
  let _ : IsReduced (Z q e j) := actualNormalizedComponentSpecialDivisor_isReduced q e _ j _
  let _ : Finite ↥(Z q e j) :=
    actualNormalizedComponentSpecialDivisor_finite q e _ j _ hNodal hDim
  let _ : Fintype ↥(Z q e j) := Fintype.ofFinite _
  let C := actualNormalizedComponentSpecialDivisor_pointEquiv q e
    (noMarks (K := K) (X := X)) j (noMarkSections q) hNodal hDim
  have hCard : Fintype.card ↥(Z q e j) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr C, hBranches]
  let b : Fin 2 ≃ Z q e j := (Fintype.equivFinOfCardEq hCard).symm
  let s := δ q e j ≫ r q e j
  let _ : LocallyOfFiniteType s := inferInstanceAs (LocallyOfFiniteType (δ q e j ≫ r q e j))
  let x := IsLocalRing.closedPoint K
  let p (a : Fin 2) := finiteReducedScheme_rationalPoint s (b a) ≫ δ q e j ≫ A.hom
  have hGround (a : Fin 2) : p a ≫ lineStructureMorphism K = 𝟙 _ := by
    change (finiteReducedScheme_rationalPoint s (b a) ≫ δ q e j ≫ A.hom) ≫ _ = _
    rw [Category.assoc, Category.assoc, hA]
    exact finiteReducedScheme_rationalPoint_ground s (b a)
  have hInject : Function.Injective p := by
    intro a a' h
    have hh := congrArg (fun t : Spec (CommRingCat.of K) ⟶ projectiveLine K => t x) h
    change A.hom (δ q e j (finiteReducedScheme_rationalPoint s (b a) x)) =
      A.hom (δ q e j (finiteReducedScheme_rationalPoint s (b a') x)) at hh
    rw [finiteReducedScheme_rationalPoint_apply, finiteReducedScheme_rationalPoint_apply] at hh
    exact b.injective ((δ q e j).isClosedEmbedding.injective (A.hom.injective hh))
  obtain ⟨B, hB, h₀, h₁⟩ := normalizeConductorEndpointPair K
    (p 0) (p 1) (hGround 0) (hGround 1) (fun h => (by decide : (0 : Fin 2) ≠ 1) (hInject h))
  let E := A ≪≫ B
  refine ⟨E, ?_, ?_⟩
  · change (A.hom ≫ B.hom) ≫ lineStructureMorphism K = _
    rw [Category.assoc, hB, hA]
  · have pE (a : Fin 2) :
        finiteReducedScheme_rationalPoint s (b a) ≫ δ q e j ≫ E.hom = p a ≫ B.hom := by
      change _ ≫ δ q e j ≫ A.hom ≫ B.hom = (_ ≫ δ q e j ≫ A.hom) ≫ B.hom
      simp only [Category.assoc]
    have hp (a : Fin 2) : p a ≫ B.hom =
        if a = 0 then affinePoint K 0 else infinityPoint K := by
      fin_cases a
      · change p 0 ≫ B.hom = (if (0 : Fin 2) = 0 then affinePoint K 0 else infinityPoint K)
        rw [ite_eq_left (rfl : (0 : Fin 2) = 0)]
        exact h₀
      · change p 1 ≫ B.hom = (if (1 : Fin 2) = 0 then affinePoint K 0 else infinityPoint K)
        rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
        exact h₁
    have hImage : Set.range (d q e j ≫ E.hom) = Set.range (δ q e j ≫ E.hom) := by
      change Set.range (E.hom ∘ d q e j) = Set.range (E.hom ∘ δ q e j)
      rw [Set.range_comp, Set.range_comp, divisorRange]
    rw [hImage]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨a, rfl⟩ := b.surjective w
      have h := congrArg (fun t : Spec (CommRingCat.of K) ⟶ projectiveLine K => t x)
        ((pE a).trans (hp a))
      change E.hom (δ q e j (finiteReducedScheme_rationalPoint s (b a) x)) = _ at h
      rw [finiteReducedScheme_rationalPoint_apply] at h
      change E.hom (δ q e j (b a)) ∈ _
      rw [h]
      by_cases ha : a = 0
      · rw [ite_eq_left ha]
        exact Or.inl ⟨x, rfl⟩
      · rw [ite_eq_right ha]
        exact Or.inr ⟨x, rfl⟩
    · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
      · refine ⟨b 0, ?_⟩
        have h := congrArg (fun t : Spec (CommRingCat.of K) ⟶ projectiveLine K => t w)
          ((pE 0).trans h₀)
        change E.hom (δ q e j (finiteReducedScheme_rationalPoint s (b 0) w)) = _ at h
        rwa [finiteReducedScheme_rationalPoint_apply] at h
      · refine ⟨b 1, ?_⟩
        have h := congrArg (fun t : Spec (CommRingCat.of K) ⟶ projectiveLine K => t w)
          ((pE 1).trans h₁)
        change E.hom (δ q e j (finiteReducedScheme_rationalPoint s (b 1) w)) = _ at h
        rwa [finiteReducedScheme_rationalPoint_apply] at h

end WP.AlgebraicGeometry.MarkedCurves

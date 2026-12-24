import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorGenusFormula
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedStableLogarithmicDegreeBound
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointNormalizedSpecialCount
import Mathlib.Data.Set.Card

/-! The original normalized components and conductor bound the number of
components and nodes by the original genus and marking count. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus Scheme.IdealSheafData
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n c : ℕ} (e : Fin (c + 1) ≃ IrreducibleComponent X)
  (s : Fin n → (Spec (CommRingCat.of K) ⟶ X)) (hs : ∀ k, s k ≫ q = 𝟙 _)

private abbrev N (j : Fin (c + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualReducedCurveComponentNormalizationMap e
private abbrev ν := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev E := actualGenericStalkNormalization_componentsIso e q
private abbrev C := actualNodalNormalizedConductor q
private abbrev w := pullback.fst (ν (X := X)) (actualNodalSingularι q) ≫ (E q e).hom
private abbrev D (j : Fin (c + 1)) := actualNormalizedComponentSpecialDivisor q e s j hs
private abbrev ιD (j : Fin (c + 1)) := actualNormalizedComponentSpecialDivisorι q e s j hs

set_option maxHeartbeats 3500000 in
-- Lift each actual smooth marking once and count the entire original conductor.
/-- The total number of actual special points is at most twice the original
number of nodes plus the marking count. -/
theorem actualStableNormalizedSpecialDivisor_total_card_le
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hSmooth : ∀ k, SmoothAt q (s k (IsLocalRing.closedPoint K))) :
    (∑ j, Nat.card ↥(D q e s hs j)) ≤ 2 * Nat.card ↥(actualNodalSingularScheme q) + n := by
  classical
  let Y := actualReducedCurveComponentNormalization e
  let p (k : Fin n) := s k (IsLocalRing.closedPoint K)
  let _ : Surjective (v e) := actualReducedCurveComponentNormalizationMap_surjective e q
  choose z hz using fun k : Fin n => (v e).surjective (p k)
  have hValue (y : Y) : ν ((E q e).inv y) = v e y := by
    have hHom : (E q e).hom ≫ v e = ν := actualGenericStalkNormalization_componentsIso_over e q
    have h : (E q e).inv ≫ ν = v e := by
      rw [← hHom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact congrArg (fun f : Y ⟶ X => f y) h
  have hLift (k : Fin n) (y : Y) (hy : v e y = p k) : y = z k := by
    have hOut : p k ∉ Set.range (actualNodalSingularι q) := by
      rw [actualNodalSingularι_range]
      exact fun h => h (hSmooth k)
    apply (E q e).inv.isOpenEmbedding.injective
    apply actualGenericStalkNormalization_injOn_off_singular q
    · change ν ((E q e).inv y) ∉ Set.range (actualNodalSingularι q)
      rw [hValue, hy]
      exact hOut
    · change ν ((E q e).inv (z k)) ∉ Set.range (actualNodalSingularι q)
      rw [hValue, hz]
      exact hOut
    · rw [hValue, hValue, hy, hz]
  let B : Set Y := Set.range (w q e)
  let T : Set Y := Set.range z
  let f (a : Σ j, ↥(D q e s hs j)) : Y := Sigma.ι (N e) a.1 (ιD q e s hs a.1 a.2)
  have hf (a : Σ j, ↥(D q e s hs j)) : f a ∈ B ∪ T := by
    let j := a.1
    let x := ιD q e s hs j a.2
    have hx : x ∈ Set.range (ιD q e s hs j) := Set.mem_range_self _
    change x ∈ Set.range (vanishingIdeal
      (actualNormalizedComponentSpecialLocus q e s j hs)).subschemeι at hx
    rw [range_subschemeι] at hx
    change x ∈ Set.range (actualNormalizedComponentConductorι q e j) ∪
      ⋃ k, Set.range (pullback.fst (Sigma.ι (N e) j ≫ v e) (s k)) at hx
    rcases hx with h | h
    · left
      rw [actualNormalizedComponentConductorι_range] at h
      exact h
    · right
      obtain ⟨k, y, hy⟩ := Set.mem_iUnion.mp h
      refine ⟨k, (hLift k (f a) ?_).symm⟩
      let a₀ := pullback.fst (Sigma.ι (N e) j ≫ v e) (s k)
      let b₀ := pullback.snd (Sigma.ι (N e) j ≫ v e) (s k)
      let _ : Subsingleton ↥(Spec (CommRingCat.of K)) :=
        PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
      have h : (Sigma.ι (N e) j ≫ v e) (a₀ y) = s k (b₀ y) :=
        congrArg (fun g : pullback (Sigma.ι (N e) j ≫ v e) (s k) ⟶ X => g y)
          (pullback.condition (f := Sigma.ι (N e) j ≫ v e) (g := s k))
      change v e (Sigma.ι (N e) j x) = p k
      rw [← hy]
      exact h.trans (congrArg (s k) (Subsingleton.elim _ _))
  have hInjective : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hz' := (sigmaι_eq_iff (N e) i j _ _).mp h
    obtain rfl : i = j := congrArg Sigma.fst hz'
    have hSame : ιD q e s hs i a = ιD q e s hs i b := by
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using hz'
    exact congrArg (Sigma.mk i) ((ιD q e s hs i).isClosedEmbedding.injective hSame)
  let _ : Finite ↥(C q) := actualNodalNormalizedConductor_finite q e hNodal hDim
  let _ (j) : Finite ↥(D q e s hs j) :=
    actualNormalizedComponentSpecialDivisor_finite q e s j hs hNodal hDim
  let _ : Finite ↥(B ∪ T) := ((Set.finite_range (w q e)).union (Set.finite_range z)).to_subtype
  have hCard : Nat.card (Σ j, ↥(D q e s hs j)) ≤ Nat.card ↥(B ∪ T) :=
    Nat.card_le_card_of_injective (fun a => ⟨f a, hf a⟩)
      (fun _ _ h => hInjective (congrArg Subtype.val h))
  have hC : B.ncard = 2 * Nat.card ↥(actualNodalSingularScheme q) := by
    rw [← Nat.card_coe_set_eq]
    let E₀ := Equiv.ofInjective (w q e) (w q e).isClosedEmbedding.injective
    exact (Nat.card_congr E₀.symm).trans
      (actualNodalNormalizedConductor_card_eq_twice_singular q e hNodal hDim)
  have hT : T.ncard ≤ n := by
    have h : Nat.card T ≤ Nat.card (Fin n) :=
      Nat.card_le_card_of_surjective (fun k => ⟨z k, Set.mem_range_self k⟩) (by
        rintro ⟨y, k, rfl⟩
        exact ⟨k, rfl⟩)
    simpa only [Nat.card_coe_set_eq, Nat.card_fin] using h
  rw [← Nat.card_sigma]
  exact hCard.trans ((Set.ncard_union_le B T).trans (by omega))

set_option maxHeartbeats 2200000 in
-- Sum the component stability inequalities and use the actual conductor genus identity.
include e hs in
/-- The number of original nodes satisfies the usual bound in fixed genus and marking count. -/
theorem actualStableNormalizedComponentAndNodeCount_bound
    [ConnectedSpace ↥X] [Finite (MarkedFamilyIso q q s s)]
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hSmooth : ∀ k, SmoothAt q (s k (IsLocalRing.closedPoint K)))
    {g : ℕ} (hRange : 2 < 2 * g + n)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g) :
    (c + 1) + 2 ≤ 2 * g + n ∧ Nat.card ↥(actualNodalSingularScheme q) + 3 ≤ 3 * g + n := by
  let g₀ (j : Fin (c + 1)) :=
    Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround q e j) 1)
  let d (j : Fin (c + 1)) := Nat.card ↥(D q e s hs j)
  let nodes := Nat.card ↥(actualNodalSingularScheme q)
  have hStable (j : Fin (c + 1)) : 3 ≤ 2 * g₀ j + d j := Nat.succ_le_of_lt
    (actualNormalizedStableLogarithmicDegreeBound q e s j hNodal hDim hs hRange hGenus)
  have hSum : 3 * (c + 1) ≤ 2 * (∑ j, g₀ j) + ∑ j, d j := by
    rw [Nat.mul_comm 3 (c + 1), Finset.mul_sum]
    have h : (∑ _j : Fin (c + 1), (3 : ℕ)) ≤ ∑ j, (2 * g₀ j + d j) :=
      Finset.sum_le_sum (fun j _ => hStable j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
      Finset.sum_add_distrib] at h
    exact h
  have hD : (∑ j, d j) ≤ 2 * nodes + n :=
    actualStableNormalizedSpecialDivisor_total_card_le q e s hs hNodal hDim hSmooth
  have hB : g + (c + 1) = (∑ j, g₀ j) + nodes + 1 := by
    have h := actualNodalConductor_nativeGenusFormula q e hNodal hDim
    rw [hGenus] at h
    exact h
  change (c + 1) + 2 ≤ 2 * g + n ∧ nodes + 3 ≤ 3 * g + n
  omega

end WP.AlgebraicGeometry.MarkedCurves

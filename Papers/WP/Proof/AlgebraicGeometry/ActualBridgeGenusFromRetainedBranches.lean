import Papers.WP.Proof.AlgebraicGeometry.ActualNodalRationalBridgeGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedBranchCount
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Mathlib.SetTheory.Cardinal.Finite

/-! The sum of unmarked special point counts on the actual normalized components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

section Count

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (s : Fin 0 → (Spec (CommRingCat.of K) ⟶ X))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))

private abbrev w := pullback.fst (actualGenericStalkCoproductMap X).fromNormalization
    (actualNodalSingularι q) ≫ (actualGenericStalkNormalization_componentsIso e q).hom

private abbrev D (j : Fin (n + 1)) :=
  actualNormalizedComponentSpecialDivisor q e s j (fun i => Fin.elim0 i)

private abbrev d (j : Fin (n + 1)) :=
  actualNormalizedComponentSpecialDivisorι q e s j (fun i => Fin.elim0 i)

set_option maxHeartbeats 2500000 in
-- Unfold the component special divisor and its closed subscheme inclusion.
omit [IsAlgClosed K] in
private theorem mem_conductor_iff (j : Fin (n + 1)) (x : N e j) :
    x ∈ Set.range (d q e s j) ↔ Sigma.ι (N e) j x ∈ Set.range (w q e) := by
  change x ∈ Set.range (vanishingIdeal (actualNormalizedComponentSpecialLocus q e
    s j (fun i => Fin.elim0 i))).subschemeι ↔ _
  rw [range_subschemeι]
  change (x ∈ Set.range (actualNormalizedComponentConductorι q e j) ∨
    x ∈ ⋃ k : Fin 0, Set.range (pullback.fst
      (Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e) (s k))) ↔ _
  rw [actualNormalizedComponentConductorι_range]
  exact ⟨fun h => h.elim id (fun hx => (Set.mem_iUnion.mp hx).elim (fun i _ => Fin.elim0 i)),
    fun h => Or.inl h⟩

set_option maxHeartbeats 2600000 in
-- Construct the inverse using the coproduct open cover and compare dependent pairs.
private def conductorEquiv : (Σ j, ↥(D q e s j)) ≃ ↥(Set.range (w q e)) := by
  let g : (Σ j, ↥(D q e s j)) → ↥(Set.range (w q e)) := fun a =>
    ⟨Sigma.ι (N e) a.1 (d q e s a.1 a.2),
      (mem_conductor_iff q e s a.1 _).mp (Set.mem_range_self _)⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have H := (sigmaι_eq_iff (N e) i j _ _).mp (congrArg Subtype.val h)
    obtain rfl : i = j := congrArg Sigma.fst H
    have h₀ : d q e s i a = d q e s i b := by
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using H
    exact congrArg (Sigma.mk i) ((d q e s i).isClosedEmbedding.injective h₀)
  · rintro ⟨y, hy⟩
    obtain ⟨j, x, hx⟩ := (sigmaOpenCover (N e)).exists_eq y
    have hy' : Sigma.ι (N e) j x ∈ Set.range (w q e) := hx.symm ▸ hy
    obtain ⟨a, ha⟩ := (mem_conductor_iff q e s j x).mpr hy'
    exact ⟨⟨j, a⟩, Subtype.ext ((congrArg (Sigma.ι (N e) j) ha).trans hx)⟩

set_option maxHeartbeats 2500000 in
-- Compare the sigma type of all special divisors with the actual global conductor.
/-- The unmarked numerical stability count sees each node twice, including both
branches of a self-node on a single normalization. -/
theorem actualUnmarkedNormalizedBranchTotal
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    (∑ j, Nat.card (originalNormalizedSpecialPoints q e s j)) =
      2 * Nat.card ↥(actualNodalSingularScheme q) := by
  classical
  let : ∀ j, Finite ↥(D q e s j) := fun j =>
    actualNormalizedComponentSpecialDivisor_finite q e s j (fun i => Fin.elim0 i)
      hNodal hDim
  let incl : actualNodalNormalizedConductor q ↪ actualReducedCurveComponentNormalization e :=
    ⟨w q e, (w q e).isClosedEmbedding.injective⟩
  let r : ↥(actualNodalNormalizedConductor q) ≃ ↥(Set.range (w q e)) :=
    Equiv.ofBijective (fun x => ⟨incl x, Set.mem_range_self x⟩) (by
      constructor
      · intro x y h
        exact incl.injective (congrArg Subtype.val h)
      · rintro ⟨y, x, rfl⟩
        exact ⟨x, rfl⟩)
  calc
    _ = ∑ j, Nat.card ↥(D q e s j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (Nat.card_congr (actualNormalizedComponentSpecialDivisor_pointEquiv q e
        s j (fun i => Fin.elim0 i) hNodal hDim)).symm
    _ = Nat.card (Σ j, ↥(D q e s j)) := Nat.card_sigma.symm
    _ = Nat.card ↥(actualNodalNormalizedConductor q) :=
      Nat.card_congr ((conductorEquiv q e s).trans r.symm)
    _ = _ := actualNodalNormalizedConductor_card_eq_twice_singular q e hNodal hDim

end Count

open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
  (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))
  [IsProper p] [IsProper q] {n : ℕ}
  (e : Fin (n + 1 + 1) ≃ IrreducibleComponent X) (e' : Fin (n + 1) ≃ IrreducibleComponent Y)
  (j : Fin (n + 1 + 1))
  (s : Fin 0 → (Spec (CommRingCat.of K) ⟶ X))
  (t : Fin 0 → (Spec (CommRingCat.of K) ⟶ Y))

set_option maxHeartbeats 2500000 in
-- Expand the two dependent finite sums before separating the deleted component.
/-- The unmarked branch counts that test stability also determine the change in
the number of nodes. No separate hypothesis on the singular loci is required. -/
theorem actualRationalBridge_singularCard_of_retainedBranches
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q)
    (hPX : topologicalKrullDim X ≤ 1) (hQY : topologicalKrullDim Y ≤ 1)
    (hBridge : Nat.card (originalNormalizedSpecialPoints p e s j) = 2)
    (hRetained : ∀ i, Nat.card (originalNormalizedSpecialPoints p e s (j.succAbove i)) =
      Nat.card (originalNormalizedSpecialPoints q e' t i)) :
    Nat.card ↥(actualNodalSingularScheme p) =
      Nat.card ↥(actualNodalSingularScheme q) + 1 := by
  let A (i : Fin (n + 1 + 1)) := Nat.card (originalNormalizedSpecialPoints p e s i)
  let B (i : Fin (n + 1)) := Nat.card (originalNormalizedSpecialPoints q e' t i)
  have hp : ∑ i, A i = 2 * Nat.card ↥(actualNodalSingularScheme p) :=
    actualUnmarkedNormalizedBranchTotal p e s hP hPX
  have hq : ∑ i, B i = 2 * Nat.card ↥(actualNodalSingularScheme q) :=
    actualUnmarkedNormalizedBranchTotal q e' t hQ hQY
  have hr : ∑ i, A (j.succAbove i) = ∑ i, B i :=
    Finset.sum_congr rfl fun i _ => hRetained i
  rw [Fin.sum_univ_succAbove A j, show A j = 2 from hBridge, hr, hq] at hp
  omega

set_option maxHeartbeats 2500000 in
-- Match the over-field component maps in the native conductor formula.
/-- The original retained normalizations and branch counts suffice for preservation
of the native genus under contraction of a two-branch rational component. -/
theorem actualRationalBridge_nativeGenus_of_retainedBranches
    [ConnectedSpace ↥X] [ConnectedSpace ↥Y]
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q)
    (hPX : topologicalKrullDim X ≤ 1) (hQY : topologicalKrullDim Y ≤ 1)
    (hZero : Module.finrank K
      (nativeStructureCohomology (actualNormalizedComponentGround p e j) 1) = 0)
    (E : ∀ i,
      actualIntegralSchemeNormalization (actualReducedCurveComponent (e (j.succAbove i)))
      ≅ actualIntegralSchemeNormalization (actualReducedCurveComponent (e' i)))
    (hE : ∀ i, (E i).hom ≫ actualNormalizedComponentGround q e' i =
      actualNormalizedComponentGround p e (j.succAbove i))
    (hBridge : Nat.card (originalNormalizedSpecialPoints p e s j) = 2)
    (hRetained : ∀ i, Nat.card (originalNormalizedSpecialPoints p e s (j.succAbove i)) =
      Nat.card (originalNormalizedSpecialPoints q e' t i)) :
    Module.finrank K (nativeStructureCohomology p 1) =
      Module.finrank K (nativeStructureCohomology q 1) :=
  actualNodalRationalBridge_nativeGenus_eq p q e e' j hP hQ hPX hQY hZero E hE
    (actualRationalBridge_singularCard_of_retainedBranches p q e e' j s t
      hP hQ hPX hQY hBridge hRetained)

end WP.AlgebraicGeometry.MarkedCurves

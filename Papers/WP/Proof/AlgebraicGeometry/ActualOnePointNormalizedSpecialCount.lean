import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationSmoothLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedBranchCount
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Mathlib.SetTheory.Cardinal.Finite

/-! Counting the actual branches and the single lifted mark on the normalized curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
  (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ q = 𝟙 _)

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualReducedCurveComponentNormalizationMap e
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev u := (actualGenericStalkNormalization_componentsIso e q).hom
private abbrev W := actualNodalNormalizedConductor q
private abbrev w := pullback.fst (f (X := X)) (actualNodalSingularι q) ≫ u q e
private abbrev z₀ := s (IsLocalRing.closedPoint K)
private abbrev D (j : Fin (n + 1)) :=
  actualNormalizedComponentSpecialDivisor q e (fun _ : Fin 1 => s) j (fun _ => hs)
private abbrev d (j : Fin (n + 1)) :=
  actualNormalizedComponentSpecialDivisorι q e (fun _ : Fin 1 => s) j (fun _ => hs)

omit [IsAlgClosed K] in
private theorem mark_fibre_unique (hSmooth : SmoothAt q (z₀ s))
    {a b : actualReducedCurveComponentNormalization e} (ha : v e a = z₀ s)
    (hb : v e b = z₀ s) : a = b := by
  let E := actualGenericStalkNormalization_componentsIso e q
  have hHom : E.hom ≫ v e = f (X := X) :=
    actualGenericStalkNormalization_componentsIso_over e q
  have hOver : E.inv ≫ f (X := X) = v e := by
    rw [← hHom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hValue (x : actualReducedCurveComponentNormalization e) : f (E.inv x) = v e x :=
    congrArg (fun t : actualReducedCurveComponentNormalization e ⟶ X => t x) hOver
  have hOut : z₀ s ∉ Set.range (actualNodalSingularι q) := by
    rw [actualNodalSingularι_range]
    intro h
    change ¬ SmoothAt q (z₀ s) at h
    exact h hSmooth
  apply E.inv.isOpenEmbedding.injective
  apply actualGenericStalkNormalization_injOn_off_singular q
  · change f (E.inv a) ∉ Set.range (actualNodalSingularι q)
    rw [hValue, ha]
    exact hOut
  · change f (E.inv b) ∉ Set.range (actualNodalSingularι q)
    rw [hValue, hb]
    exact hOut
  · rw [hValue, hValue, ha, hb]

omit [IsAlgClosed K] in
private theorem mark_preimage_iff {z : actualReducedCurveComponentNormalization e}
    (hz : v e z = z₀ s)
    (hSmooth : SmoothAt q (z₀ s)) (j : Fin (n + 1)) (x : N e j) :
    x ∈ Set.range (pullback.fst (Sigma.ι (N e) j ≫ v e) s) ↔ Sigma.ι (N e) j x = z := by
  let p := Sigma.ι (N e) j ≫ v e
  let a := pullback.fst p s
  let b := pullback.snd p s
  let k := IsLocalRing.closedPoint K
  let : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  change x ∈ Set.range a ↔ _
  constructor
  · rintro ⟨t, rfl⟩
    apply mark_fibre_unique q e s hSmooth _ hz
    have h := congrArg (fun g : pullback p s ⟶ X => g t) (pullback.condition (f := p) (g := s))
    change p (a t) = s (b t) at h
    exact h.trans (congrArg s (Subsingleton.elim (b t) k))
  · intro hx
    have h : p x = s k := (congrArg (v e) hx).trans hz
    obtain ⟨t, ht, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback p s) x k h
    exact ⟨t, ht⟩

omit [IsAlgClosed K] in
private theorem special_range_iff {z : actualReducedCurveComponentNormalization e}
    (hz : v e z = z₀ s)
    (hSmooth : SmoothAt q (z₀ s)) (j : Fin (n + 1)) (x : N e j) :
    x ∈ Set.range (d q e s hs j) ↔ Sigma.ι (N e) j x ∈ Set.range (w q e) ∪ {z} := by
  change x ∈ Set.range (vanishingIdeal (actualNormalizedComponentSpecialLocus q e
    (fun _ : Fin 1 => s) j (fun _ => hs))).subschemeι ↔ _
  rw [range_subschemeι]
  change (x ∈ Set.range (actualNormalizedComponentConductorι q e j) ∨
    x ∈ ⋃ _k : Fin 1, Set.range (pullback.fst (Sigma.ι (N e) j ≫ v e) s)) ↔ _
  rw [actualNormalizedComponentConductorι_range]
  simp only [Set.preimage, Set.mem_ofPred_eq, Set.mem_iUnion, exists_const, Set.mem_union,
    Set.mem_singleton_iff]
  exact or_congr Iff.rfl (mark_preimage_iff q e s hz hSmooth j x)

omit [IsAlgClosed K] in
private theorem mark_not_conductor {z : actualReducedCurveComponentNormalization e}
    (hz : v e z = z₀ s)
    (hSmooth : SmoothAt q (z₀ s)) : z ∉ Set.range (w q e) := by
  rintro ⟨a, rfl⟩
  have hOver : w q e ≫ v e =
      pullback.snd (f (X := X)) (actualNodalSingularι q) ≫ actualNodalSingularι q := by
    rw [w, Category.assoc, actualGenericStalkNormalization_componentsIso_over e q,
      pullback.condition]
  have hx : z₀ s ∈ Set.range (actualNodalSingularι q) := by
    refine ⟨pullback.snd (f (X := X)) (actualNodalSingularι q) a, ?_⟩
    exact (congrArg (fun p : W q ⟶ X => p a) hOver).symm.trans hz
  rw [actualNodalSingularι_range] at hx
  change ¬ SmoothAt q (z₀ s) at hx
  exact hx hSmooth

set_option maxHeartbeats 2600000 in
-- The point equivalence uses the actual component coprojections and the lifted section.
private def allSpecialEquiv {z : actualReducedCurveComponentNormalization e} (hz : v e z = z₀ s)
    (hSmooth : SmoothAt q (z₀ s)) :
    (Σ j, ↥(D q e s hs j)) ≃ ↥(Set.range (w q e) ∪ {z}) := by
  let g : (Σ j, ↥(D q e s hs j)) → ↥(Set.range (w q e) ∪ {z}) := fun a =>
    ⟨Sigma.ι (N e) a.1 (d q e s hs a.1 a.2),
      (special_range_iff q e s hs hz hSmooth a.1 _).mp (Set.mem_range_self _)⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have H := (sigmaι_eq_iff (N e) i j _ _).mp (congrArg Subtype.val h)
    obtain rfl : i = j := congrArg Sigma.fst H
    have h₀ : d q e s hs i a = d q e s hs i b := by
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using H
    exact congrArg (Sigma.mk i) ((d q e s hs i).isClosedEmbedding.injective h₀)
  · rintro ⟨y, hy⟩
    obtain ⟨j, x, hx⟩ := (sigmaOpenCover (N e)).exists_eq y
    have hy' : Sigma.ι (N e) j x ∈ Set.range (w q e) ∪ {z} := hx.symm ▸ hy
    obtain ⟨a, ha⟩ := (special_range_iff q e s hs hz hSmooth j x).mpr hy'
    exact ⟨⟨j, a⟩, Subtype.ext ((congrArg (Sigma.ι (N e) j) ha).trans hx)⟩

set_option maxHeartbeats 2500000 in
-- Counting the conductor and the original section uses their actual restricted coprojections.
/-- Across the actual normalized components, the original branch and
mark divisors contain two points per original node and one marked point. -/
theorem actualOnePointNormalizedSpecialCount (hNodal : AtWorstNodal q)
    (hSmooth : SmoothAt q (z₀ s)) (hDim : topologicalKrullDim X ≤ 1) :
    (∑ j, Nat.card ↥(D q e s hs j)) = 2 * Nat.card ↥(actualNodalSingularScheme q) + 1 := by
  classical
  let : Surjective (v e) := actualReducedCurveComponentNormalizationMap_surjective e q
  obtain ⟨z, hz⟩ := (v e).surjective (z₀ s)
  let : ∀ j, Finite ↥(D q e s hs j) := fun j =>
    actualNormalizedComponentSpecialDivisor_finite q e (fun _ : Fin 1 => s) j (fun _ => hs)
      hNodal hDim
  let : Finite ↥(W q) := actualNodalNormalizedConductor_finite q e hNodal hDim
  let E := allSpecialEquiv q e s hs hz hSmooth
  let wEquiv := Equiv.ofInjective (w q e) (w q e).isClosedEmbedding.injective
  have hDisjoint : Disjoint (Set.range (w q e))
      ({z} : Set (actualReducedCurveComponentNormalization e)) := by
    apply Set.disjoint_right.mpr
    intro x hx hRange
    have hxz : x = z := Set.mem_singleton_iff.mp hx
    exact mark_not_conductor q e s hz hSmooth (hxz ▸ hRange)
  let F : ↥(Set.range (w q e) ∪ {z}) ≃ (W q ⊕ PUnit.{1}) := (Equiv.Set.union hDisjoint).trans
    (Equiv.sumCongr wEquiv.symm (Equiv.Set.singleton z))
  have hBranches : Nat.card ↥(W q) = 2 * Nat.card ↥(actualNodalSingularScheme q) :=
    actualNodalNormalizedConductor_card_eq_twice_singular q e hNodal hDim
  have hMark : Nat.card PUnit.{1} = 1 := Nat.card_unique
  calc
    (∑ j, Nat.card ↥(D q e s hs j)) = Nat.card (Σ j, ↥(D q e s hs j)) := Nat.card_sigma.symm
    _ = Nat.card (W q ⊕ PUnit.{1}) := Nat.card_congr (E.trans F)
    _ = 2 * Nat.card ↥(actualNodalSingularScheme q) + 1 := by
      rw [Nat.card_sum, hBranches, hMark]

end WP.AlgebraicGeometry.MarkedCurves

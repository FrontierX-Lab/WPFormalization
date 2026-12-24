import Papers.WP.Proof.AlgebraicGeometry.ActualRationalNormalizedMarkedFinitenessFromSections
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericStalkNormalizationIsoLift
import Papers.WP.Proof.AlgebraicGeometry.ActualSchemeCoproductConnectedComponentIso
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedSpecialPointTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentAutomorphismFiniteness
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroCurveNormalizationClassification
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentCanonicalFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor

/-! Reduction of the original nodal stabilizer to normalized components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsNoetherian X] [IsReduced X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {n m : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (s : Fin m → (Spec (CommRingCat.of K) ⟶ X))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)
private abbrev P (j : Fin (n + 1)) := originalNormalizedSpecialPoints q e s j
private abbrev g (j : Fin (n + 1)) :=
  Module.finrank K (nativeStructureCohomology (v e j ≫ q) 1)

private abbrev PositiveGenusStabilizer (j : Fin (n + 1)) :=
  ∀ {k : ℕ} (p : Fin k ≃ P q e s j),
    (2 ≤ g q e j ∨ (0 < g q e j ∧ (P q e s j).Nonempty)) →
      Finite (MarkedFamilyIso (v e j ≫ q) (v e j ≫ q)
        (fun i => (p i).val) (fun i => (p i).val))

omit [IsAlgClosed K] in
private theorem point_over (j : Fin (n + 1)) (p : P q e s j) :
    p.val ≫ v e j ≫ q = 𝟙 _ := by
  have hp := p.property.1
  change p.val ≫ (Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e) ≫ q =
    𝟙 _ at hp
  rw [actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc] at hp
  exact hp

private theorem finite_specialPoints (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) (j : Fin (n + 1)) : Finite (P q e s j) := by
  let : Finite ↥(actualNormalizedComponentSpecialDivisor q e s j hMark) :=
    actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  exact Finite.of_equiv _ (actualNormalizedComponentSpecialDivisor_pointEquiv q e s j
    hMark hNodal hDim)

set_option maxHeartbeats 1600000 in
-- The genus and branch-and-mark count are computed on the same normalized component.
private theorem finite_component (hNodal : AtWorstNodal q) (j : Fin (n + 1))
    (hNumeric : 2 < 2 * g q e j + Nat.card (P q e s j))
    {k : ℕ} (p : Fin k ≃ P q e s j) (hPositive : PositiveGenusStabilizer q e s j) :
    Finite (MarkedFamilyIso (v e j ≫ q) (v e j ≫ q)
      (fun i => (p i).val) (fun i => (p i).val)) := by
  let t (i : Fin k) := (p i).val
  have ht (i : Fin k) : t i ≫ v e j ≫ q = 𝟙 _ := point_over q e s j (p i)
  have hCard : Nat.card (P q e s j) = k := (Nat.card_congr p).symm.trans (Nat.card_fin k)
  rw [hCard] at hNumeric
  by_cases hZero : g q e j = 0
  · have hk : 3 ≤ k := by omega
    have hInj : Function.Injective t := fun _ _ h => p.injective (Subtype.ext h)
    let i := actualReducedCurveComponentι (e j)
    have hI : Set.range i ∈ irreducibleComponents X := by
      change Set.range (actualReducedCurveComponentι (e j)) ∈ irreducibleComponents X
      rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
      exact (e j).property
    let H := actualNormalizedComponentPrestableFieldFibre q e j hNodal
    let : Module.Finite K (nativeStructureCohomology (v e j ≫ q) 1) := H.finiteH1
    have h₀ : Subsingleton (nativeStructureCohomology (v e j ≫ q) 1) :=
      (Module.finrank_zero_iff (R := K)).mp hZero
    obtain ⟨E, hE⟩ :=
      exists_actualGenusZeroNodalClosedComponentNormalization_projectiveLineIso q hNodal i hI h₀
    exact finite_actualNormalizedRationalMarkedAutomorphisms (v e j ≫ q) t ht hk hInj E hE
  · have hPos : 2 ≤ g q e j ∨ (0 < g q e j ∧ (P q e s j).Nonempty) := by
      by_cases hTwo : 2 ≤ g q e j
      · exact Or.inl hTwo
      · have hk : 0 < k := by omega
        let t := p ⟨0, hk⟩
        exact Or.inr ⟨Nat.pos_of_ne_zero hZero, ⟨t.val, t.property⟩⟩
    exact hPositive p hPos

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2500000 in
-- The original automorphism lifts to the original normalization and permutes its branches.
/-- The original nodal marked stabilizer is finite if its normalized
positive-genus components have finite original marked stabilizers. -/
theorem finite_actualNumericallyStableNodalMarkedAutomorphisms_of_positiveGenus
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (hNumeric : ∀ j, 2 < 2 * g q e j + Nat.card (P q e s j))
    (hPositive : ∀ j, PositiveGenusStabilizer q e s j) :
    Finite (MarkedFamilyIso q q s s) := by
  classical
  let : ∀ j, Finite (P q e s j) := finite_specialPoints q e s hMark hNodal hDim
  let FT (j : Fin (n + 1)) := Fintype.ofFinite (P q e s j)
  let k (j : Fin (n + 1)) := @Fintype.card (P q e s j) (FT j)
  let e₀ (j : Fin (n + 1)) : Fin (k j) ≃ P q e s j :=
    (@Fintype.equivFin (P q e s j) (FT j)).symm
  let t (j : Fin (n + 1)) (i : Fin (k j)) := (e₀ j i).val
  have hFin (j : Fin (n + 1)) :
      Finite (MarkedFamilyIso (v e j ≫ q) (v e j ≫ q) (t j) (t j)) :=
    finite_component q e s hNodal j (hNumeric j) (e₀ j) (hPositive j)
  let : ∀ j, ConnectedSpace (N e j) := fun j => inferInstance
  refine finiteMarkedFamilyIso_of_originalNormalization e q s k t hFin fun a j => ?_
  let Niso := actualNormalizedComponentCoproductIso_of_automorphism e q a.iso
  obtain ⟨l, b, hb⟩ := exists_actualSchemeCoproduct_componentIso (N e) (N e) Niso j
  have hproj (i : Fin (n + 1)) :
      Sigma.ι (N e) i ≫ actualReducedCurveComponentNormalizationMap e = v e i :=
    Sigma.ι_comp_desc _ _
  have hν := actualNormalizedComponentCoproductIso_of_automorphism_over e q a.iso
  have h₀ : b.hom ≫ v e l = v e j ≫ a.iso.hom := by
    rw [← hproj l, ← Category.assoc, hb, Category.assoc, hν, ← Category.assoc, hproj]
  have h₁ : b.hom ≫ (v e l ≫ q) = v e j ≫ q := by
    rw [← Category.assoc, h₀, Category.assoc, a.hom_over]
  let p : P q e s j ≃ P q e s l := originalNormalizedSpecialPointsEquiv_of_transport q e s a b
    (by simpa only [hproj] using h₀)
  let u := (e₀ j).trans (p.trans (e₀ l).symm)
  refine ⟨⟨l, u, b, h₁, ?_⟩, h₀.symm⟩
  intro i
  have hp := congrArg Subtype.val ((e₀ l).apply_symm_apply (p (e₀ j i)))
  exact hp.symm

end WP.AlgebraicGeometry.MarkedCurves

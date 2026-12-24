import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClopenPowerCover

/-! The original component restriction of the actual normalized conductor
counts its unmarked rational special points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)

private abbrev D := actualNodalSingularScheme q
private abbrev B := actualNodalNormalizedConductor q
private abbrev N := (actualGenericStalkCoproductMap X).normalization
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
private abbrev a : B q ⟶ N (X := X) := pullback.fst f (g q)
private abbrev b : B q ⟶ D q := pullback.snd f (g q)

set_option maxHeartbeats 2900000 in
-- Compare the actual conductor and the unmarked special divisor by their literal support.
include hNodal hDim in
/-- The branches lying on one original normalized component are counted
by that component's actual rational special points after all marks are omitted. -/
theorem actualNodalNormalizedConductor_component_ncard (j : Fin (n + 1)) :
    ((a q) ⁻¹' Set.range (actualNormalizationComponentι q e j)).ncard =
      Nat.card (originalNormalizedSpecialPoints q e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ X)) j) := by
  let E := actualGenericStalkNormalization_componentsIso e q
  let π := actualNormalizationComponentι q e j
  let I := Sigma.ι
    (fun j => actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))) j
  let U := a q ≫ E.hom
  let C := actualNormalizedComponentConductor q e j
  let c : C ⟶ B q := pullback.snd I U
  let d := actualNormalizedComponentConductorι q e j
  let s : Fin 0 → (Spec (CommRingCat.of K) ⟶ X) := Fin.elim0
  let hs : ∀ i, s i ≫ q = 𝟙 _ := fun i => Fin.elim0 i
  let T := actualNormalizedComponentSpecialDivisor q e s j hs
  let t := actualNormalizedComponentSpecialDivisorι q e s j hs
  have hc : Set.range c = (a q) ⁻¹' Set.range π := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      have h : I (d z) = E.hom (a q (c z)) :=
        congrArg (fun m : C ⟶ _ => m z) (pullback.condition (f := I) (g := U))
      refine ⟨d z, ?_⟩
      have hcancel : E.inv (E.hom (a q (c z))) = a q (c z) := by
        change (E.hom ≫ E.inv) (a q (c z)) = _
        rw [E.hom_inv_id]
        rfl
      exact (congrArg E.inv h).trans hcancel
    · rintro ⟨z, hz⟩
      have h : I z = U w := by
        have h' := congrArg E.hom hz
        change E.hom (E.inv (I z)) = E.hom (a q w) at h'
        have hcancel : E.hom (E.inv (I z)) = I z := by
          change (E.inv ≫ E.hom) (I z) = _
          rw [E.inv_hom_id]
          rfl
        rwa [hcancel] at h'
      obtain ⟨p, _, hp⟩ :=
        Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback I U) z w h
      exact ⟨p, hp⟩
  have ht : Set.range t = Set.range d := by
    change Set.range (Scheme.IdealSheafData.vanishingIdeal
      (actualNormalizedComponentSpecialLocus q e s j hs)).subschemeι = Set.range d
    rw [Scheme.IdealSheafData.range_subschemeι]
    change Set.range d ∪ (⋃ i : Fin 0, Set.range (pullback.fst _ (s i))) = Set.range d
    simp
  rw [← Nat.card_coe_set_eq, ← hc]
  calc
    Nat.card (Set.range c) = Nat.card C :=
      (Nat.card_congr (Equiv.ofInjective c c.isOpenEmbedding.injective)).symm
    _ = Nat.card (Set.range d) := Nat.card_congr (Equiv.ofInjective d d.isClosedEmbedding.injective)
    _ = Nat.card T := by
      rw [← ht]
      exact (Nat.card_congr (Equiv.ofInjective t t.isClosedEmbedding.injective)).symm
    _ = _ := Nat.card_congr
      (actualNormalizedComponentSpecialDivisor_pointEquiv q e s j hs hNodal hDim)

set_option maxHeartbeats 2200000 in
-- Lift the actual intersection point from each component to the same singular scheme point.
omit [IsAlgClosed K] in
/-- An original node in two original components gives a conductor branch
on each component, with the same original singular point. -/
theorem actualNodalNormalizedConductor_externalBranch_of_component_intersection
    {j l : Fin (n + 1)} (hjl : j ≠ l) {x : X}
    (hj : x ∈ (e j).val) (hl : x ∈ (e l).val) (hx : x ∈ Set.range (g q)) :
    ∃ c ∈ (a q) ⁻¹' Set.range (actualNormalizationComponentι q e j),
      ∃ c' ∉ (a q) ⁻¹' Set.range (actualNormalizationComponentι q e j), b q c = b q c' := by
  obtain ⟨z, hz⟩ := hx
  have lift (k : Fin (n + 1)) (hk : x ∈ (e k).val) :
      ∃ c : B q, b q c = z ∧ a q c ∈ Set.range (actualNormalizationComponentι q e k) := by
    let I := actualReducedCurveComponentι (e k)
    let ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k))
    let π := actualNormalizationComponentι q e k
    have hr : Set.range I = (e k).val := by
      rw [show I = actualReducedCurveComponentι (e k) from rfl, actualReducedCurveComponentι,
        Scheme.IdealSheafData.range_subschemeι]
      rfl
    obtain ⟨y, hy⟩ := hr.symm ▸ hk
    let _ : Surjective ν := actualIntegralSchemeNormalizationMap_surjective (I ≫ q)
    obtain ⟨w, hw⟩ := ν.surjective y
    have he : f (π w) = g q z := by
      have h := congrArg (fun a => a w) (actualNormalizationComponentι_comp_normalization q e k)
      change f (π w) = I (ν w) at h
      rw [h, hw, hy, hz]
    obtain ⟨c, hc, hc'⟩ :=
      Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f (g q)) (π w) z he
    exact ⟨c, hc', w, hc.symm⟩
  obtain ⟨c, hc, hca⟩ := lift j hj
  obtain ⟨c', hc', hca'⟩ := lift l hl
  refine ⟨c, hca, c', ?_, hc.trans hc'.symm⟩
  intro hv
  have disj := actualNormalizationComponentι_pairwise_disjoint q e hjl
  exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr disj) hv hca'

end WP.AlgebraicGeometry.MarkedCurves

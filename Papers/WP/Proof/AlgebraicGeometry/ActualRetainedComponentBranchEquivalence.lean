import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentExistsSpecialPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre

/-! Branches on a retained component of a curve with one contracted component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem smoothAt_iff_on_open {K : Type} [Field K] {X U : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (u : U ⟶ X) [IsOpenImmersion u] (x : U) :
    SmoothAt q (u x) ↔ SmoothAt (u ≫ q) x := by
  refine ⟨smoothAt_openImmersion q u, ?_⟩
  rintro ⟨Z, f, hf, z, hz, h⟩
  let _ : IsOpenImmersion f := hf
  refine ⟨Z, f ≫ u, inferInstance, z, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, hz]
  · rw [Category.assoc]
    exact h

section Component

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N (i : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))

private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)

private abbrev noMarks (K : Type) [Field K] (X : Scheme.{0}) :
    Fin 0 → (Spec (CommRingCat.of K) ⟶ X) := Fin.elim0

private abbrev d := actualNormalizedComponentSpecialDivisorι q e (noMarks K X) j
  (fun i => Fin.elim0 i)

set_option maxHeartbeats 2200000 in
-- Identify the two actual pullback projections under the normalization isomorphism.
omit [IsAlgClosed K] in
private theorem conductor_iff_singular (x : N e j) :
    x ∈ Set.range (actualNormalizedComponentConductorι q e j) ↔
      v e j x ∈ Set.range (actualNodalSingularι q) := by
  let f := (actualGenericStalkCoproductMap X).fromNormalization
  let g := actualNodalSingularι q
  let E := actualGenericStalkNormalization_componentsIso e q
  let a := Sigma.ι (N e) j
  let z := E.inv (a x)
  have hx : f z = v e j x := by
    change (E.inv ≫ f) (a x) = _
    have h : E.hom ≫ actualReducedCurveComponentNormalizationMap e = f :=
      actualGenericStalkNormalization_componentsIso_over e q
    rw [← h, Iso.inv_hom_id_assoc]
    change (Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e) x = _
    rw [actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc]
  rw [actualNormalizedComponentConductorι_range]
  change a x ∈ Set.range (pullback.fst f g ≫ E.hom) ↔ v e j x ∈ Set.range g
  constructor
  · rintro ⟨w, hw⟩
    have hw' : pullback.fst f g w = z := by
      change _ = E.inv (a x)
      rw [← hw, ← Scheme.Hom.comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine ⟨pullback.snd f g w, ?_⟩
    change (pullback.snd f g ≫ g) w = _
    rw [← pullback.condition, Scheme.Hom.comp_apply, hw', hx]
  · rintro ⟨u, hu⟩
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := f) (g := g) z u (hx.trans hu.symm)
    refine ⟨w, ?_⟩
    rw [Scheme.Hom.comp_apply, hw]
    change (E.inv ≫ E.hom) (a x) = a x
    rw [Iso.inv_hom_id]
    rfl

set_option maxHeartbeats 2500000 in
-- Expand the special divisor and the empty marked part on the same component.
omit [IsAlgClosed K] in
private theorem branch_iff (x : N e j) :
    x ∈ Set.range (d q e j) ↔ ¬ SmoothAt q (v e j x) := by
  change x ∈ Set.range (vanishingIdeal (actualNormalizedComponentSpecialLocus q e
    (noMarks K X) j (fun i => Fin.elim0 i))).subschemeι ↔ _
  rw [range_subschemeι]
  change (x ∈ Set.range (actualNormalizedComponentConductorι q e j) ∨
    x ∈ ⋃ i : Fin 0, Set.range (pullback.fst
      (Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e) (noMarks K X i))) ↔ _
  rw [conductor_iff_singular, actualNodalSingularι_range]
  exact ⟨fun h => h.elim id (fun hx => (Set.mem_iUnion.mp hx).elim (fun i _ => Fin.elim0 i)),
    fun h => Or.inl h⟩

set_option maxHeartbeats 2500000 in
-- Compare the special-divisor scheme with its point set via the closed embedding.
/-- On an unmarked component the special points are precisely the normalized points
over the nonsmooth locus, with both points retained in the case of a self-node. -/
def actualUnmarkedBranchEquivNonSmooth (hp : AtWorstNodal q)
    (hd : topologicalKrullDim X ≤ 1) :
    ↥(originalNormalizedSpecialPoints q e (noMarks K X) j) ≃
      {x : N e j // ¬ SmoothAt q (v e j x)} := by
  let g := actualNormalizedComponentSpecialDivisor_pointEquiv q e (noMarks K X) j
    (fun i => Fin.elim0 i) hp hd
  let i : actualNormalizedComponentSpecialDivisor q e (noMarks K X) j
      (fun a => Fin.elim0 a) ↪ N e j := ⟨d q e j, (d q e j).isClosedEmbedding.injective⟩
  let r : ↥(actualNormalizedComponentSpecialDivisor q e (noMarks K X) j
      (fun a => Fin.elim0 a)) ≃ ↥(Set.range (d q e j)) :=
    Equiv.ofBijective (fun x => ⟨i x, Set.mem_range_self x⟩) (by
      constructor
      · intro x y h
        have hv := congrArg (fun z : ↥(Set.range (d q e j)) => z.val) h
        exact i.injective hv
      · rintro ⟨y, x, rfl⟩
        exact ⟨x, rfl⟩)
  exact g.symm.trans (r.trans (Equiv.subtypeEquiv (Equiv.refl _) (branch_iff q e j)))

end Component

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K))
    [IsProper p] [IsProper q] {m n : ℕ}
    (e : Fin (m + 1) ≃ IrreducibleComponent X) (e' : Fin (n + 1) ≃ IrreducibleComponent Y)
    (j i : Fin (m + 1)) (k : Fin (n + 1))

set_option maxHeartbeats 2600000 in
-- Transport both smooth charts and the normalization projection across the contraction.
/-- Over a singular contraction point the retained branches were already singular,
because they met a different component. Elsewhere the local open charts compare
smoothness. The result does not require a bijection between the two node sets. -/
def actualRetainedComponentBranchEquivalence (c : X ⟶ Y) (hc : c ≫ q = p)
    (z : Y) (hz : ¬ SmoothAt q z) (hFibre : ∀ x : X, c x = z → x ∈ (e j).val)
    (hOpen : ∀ x : X, c x ≠ z → ∃ U : X.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ c))
    (hne : i ≠ j) (E : N e i ≅ N e' k) (hE : E.hom ≫ v e' k = v e i ≫ c)
    (hp : AtWorstNodal p) (hq : AtWorstNodal q)
    (hX : topologicalKrullDim X ≤ 1) (hY : topologicalKrullDim Y ≤ 1) :
    ↥(originalNormalizedSpecialPoints p e (noMarks K X) i) ≃
      ↥(originalNormalizedSpecialPoints q e' (noMarks K Y) k) := by
  refine (actualUnmarkedBranchEquivNonSmooth p e i hp hX).trans
    (Equiv.trans ?_ (actualUnmarkedBranchEquivNonSmooth q e' k hq hY).symm)
  refine Equiv.subtypeEquiv E.hom.homeomorph.toEquiv ?_
  intro x
  change (¬ SmoothAt p (v e i x)) ↔ ¬ SmoothAt q ((E.hom ≫ v e' k) x)
  rw [hE]
  change (¬ SmoothAt p (v e i x)) ↔ ¬ SmoothAt q (c (v e i x))
  by_cases h : c (v e i x) = z
  · have hi : v e i x ∈ (e i).val := by
      have hR : Set.range (actualReducedCurveComponentι (e i)) = (e i).val := by
        rw [actualReducedCurveComponentι, range_subschemeι]
        rfl
      rw [← hR]
      exact ⟨actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e i)) x, rfl⟩
    have hS := actualDistinctCurveComponents_inter_subset_singular p e i j hne
      (show v e i x ∈ (e i).val ∩ (e j).val from ⟨hi, hFibre _ h⟩)
    rw [actualNodalSingularι_range] at hS
    rw [h]
    exact iff_of_true hS hz
  · obtain ⟨U, hx, hu⟩ := hOpen _ h
    let y : U := ⟨v e i x, hx⟩
    let _ : IsOpenImmersion (U.ι ≫ c) := hu
    apply not_congr
    change SmoothAt p (U.ι y) ↔ SmoothAt q ((U.ι ≫ c) y)
    rw [smoothAt_iff_on_open p U.ι y, smoothAt_iff_on_open q (U.ι ≫ c) y, Category.assoc, hc]

end WP.AlgebraicGeometry.MarkedCurves

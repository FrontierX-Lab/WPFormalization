import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationGenuineMarkLift
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalComponentConductorAutomorphisms
import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroCurveNormalizationClassification

/-! Actual normalized special points include both branches of genuine
original self-nodes as well as the original ordered marks. A rational
normalized component of a stable marked curve has at least three such
points when the actual conductor square is the original pushout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineGeometry
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev nu := actualReducedCurveComponentNormalizationMap e
private abbrev jN := Sigma.ι (N e) j
private abbrev jX := jN e j ≫ nu e
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
private abbrev u :=
  pullback.fst (f (X := X)) (g q) ≫ (actualGenericStalkNormalization_componentsIso e q).hom
private abbrev v := pullback.snd (f (X := X)) (g q)
private abbrev FieldPoint (Y : Scheme.{0}) := Spec (CommRingCat.of K) ⟶ Y

/-- The actual original rational special points on this normalized
component consist of points mapping to the original marked sections
and actual branch points in the original conductor. -/
def originalNormalizedSpecialPoints : Set (FieldPoint (K := K) (N e j)) :=
  {p | p ≫ jX e j ≫ q = 𝟙 _ ∧
    ((∃ r : FieldPoint (K := K) (actualNodalNormalizedConductor q),
      p ≫ jN e j = r ≫ u q e) ∨ (∃ k : Fin m, p ≫ jX e j = s k))}

omit [AlgebraicGeometry.IsNoetherian X] in
private theorem componentProjection_genericStalk_isIso :
    IsIso ((jX e j).stalkMap (genericPoint (N e j))) := by
  let i := actualReducedCurveComponentι (e j)
  have hi : Set.range i = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, range_subschemeι]
    rfl
  have hExact : jX e j = actualIntegralSchemeNormalizationMap _ ≫ i := Sigma.ι_comp_desc _ _
  rw [hExact]
  exact actualNormalizedClosedComponent_genericStalk_isIso i (hi.symm ▸ (e j).property)

omit [IsAlgClosed K] in
private theorem normalizedCoproduct_conductorPushout
    (H : IsPushout (pullback.fst (f (X := X)) (g q)) (v q) (f (X := X)) (g q)) :
    IsPushout (u q e) (v q) (nu e) (g q) := by
  apply H.of_iso (Iso.refl _) (actualGenericStalkNormalization_componentsIso e q)
    (Iso.refl _) (Iso.refl _)
  · simp [u]
  · simp
  · simpa only [Iso.refl_hom, Category.comp_id] using
      (actualGenericStalkNormalization_componentsIso_over e q).symm
  · simp

set_option maxHeartbeats 3400000 in
-- Derive the contradiction using the actual finite normalized conductor and actual special-point lifts.
/-- A genuine rational normalized component of a field curve with
finite original marked automorphisms cannot confine the complete set
of its original rational special points to a pair. -/
theorem originalNormalizedSpecialPoints_not_contained_in_pair_of_conductorPushout
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (H : IsPushout (pullback.fst (f (X := X)) (g q)) (v q) (f (X := X)) (g q))
    (sGround : ∀ k, s k ≫ q = 𝟙 _) [Finite (MarkedFamilyIso q q s s)]
    (E : projectiveLine K ≅ N e j) (hE : E.hom ≫ jX e j ≫ q = lineStructureMorphism K)
    (p r : FieldPoint (K := K) (N e j)) (hpr : p ≠ r)
    (hp : p ≫ jX e j ≫ q = 𝟙 _) (hr : r ≫ jX e j ≫ q = 𝟙 _) :
    ¬ originalNormalizedSpecialPoints q e s j ⊆ {p, r} := by
  intro hFew
  let _ : IsIntegral (projectiveLine K) := projectiveLine_integral K
  let _ : IsIso ((jX e j).stalkMap (genericPoint (N e j))) :=
    componentProjection_genericStalk_isIso e j
  let L := E.hom ≫ jN e j ≫ nu e
  have hPoint : E.hom (genericPoint (projectiveLine K)) = genericPoint (N e j) :=
    genericPoint_eq_of_isOpenImmersion E.hom
  have hStalk : IsIso (L.stalkMap (genericPoint (projectiveLine K))) := by
    change IsIso ((E.hom ≫ jX e j).stalkMap (genericPoint (projectiveLine K)))
    let _ : IsIso ((jX e j).stalkMap (E.hom (genericPoint (projectiveLine K)))) := by
      rw [hPoint]
      infer_instance
    rw [Scheme.Hom.stalkMap_comp]
    infer_instance
  obtain ⟨points, hGround, ⟨Hpoints⟩⟩ :=
    actualNodalNormalizedConductor_rationalPoints_isColimit q e hNodal hDim
  obtain ⟨t, ht⟩ := actualReducedCurveComponentNormalization_lift_marks e q s
  let p' := p ≫ E.inv
  let r' := r ≫ E.inv
  have hp' : p' ≫ lineStructureMorphism K = 𝟙 _ := by
    change (p ≫ E.inv) ≫ lineStructureMorphism K = _
    rw [← hE, Category.assoc, Iso.inv_hom_id_assoc]
    exact hp
  have hr' : r' ≫ lineStructureMorphism K = 𝟙 _ := by
    change (r ≫ E.inv) ≫ lineStructureMorphism K = _
    rw [← hE, Category.assoc, Iso.inv_hom_id_assoc]
    exact hr
  have hpr' : p' ≠ r' := fun h ↦ hpr ((cancel_mono E.inv).mp h)
  apply finiteMarkedAutomorphisms_preclude_twoPointConductorComponent (N e) j E q s
    (u q e) (v q) (nu e) (g q) (normalizedCoproduct_conductorPushout q e H)
    (by simpa only [jX, Category.assoc] using hE) hStalk points Hpoints t ht p' r' hpr' hp' hr'
  · intro k x hx
    have hxW : (x ≫ E.hom) ≫ jN e j = points k ≫ u q e := by
      simpa only [Category.assoc] using hx
    have hg : (x ≫ E.hom) ≫ jX e j ≫ q = 𝟙 _ := by
      calc
        _ = ((x ≫ E.hom) ≫ jN e j) ≫ nu e ≫ q := by simp only [jX, Category.assoc]
        _ = (points k ≫ u q e) ≫ nu e ≫ q := congrArg (· ≫ nu e ≫ q) hxW
        _ = points k ≫ actualNodalNormalizedConductorMap q ≫ q := by
          simp only [u, Category.assoc, nu, actualNodalNormalizedConductorMap]
          rw [← Category.assoc (actualGenericStalkNormalization_componentsIso e q).hom,
            actualGenericStalkNormalization_componentsIso_over]
        _ = _ := hGround k
    have hxPR := hFew ⟨hg, Or.inl ⟨points k, hxW⟩⟩
    rcases hxPR with h | h
    · exact Or.inl ((cancel_mono E.hom).mp (h.trans (by simp [p'])))
    · exact Or.inr ((cancel_mono E.hom).mp (h.trans (by simp [r'])))
  · intro k x hx
    have hxM : (x ≫ E.hom) ≫ jX e j = s k := by
      change x ≫ E.hom ≫ jN e j = t k at hx
      rw [← ht k, ← hx]
      simp only [jX, Category.assoc]
    have hg : (x ≫ E.hom) ≫ jX e j ≫ q = 𝟙 _ := by
      rw [← Category.assoc, hxM, sGround]
    have hxPR := hFew ⟨hg, Or.inr ⟨k, hxM⟩⟩
    rcases hxPR with h | h
    · exact Or.inl ((cancel_mono E.hom).mp (h.trans (by simp [p'])))
    · exact Or.inr ((cancel_mono E.hom).mp (h.trans (by simp [r'])))

omit [IsAlgClosed K] [CharZero K] in
private theorem originalAffinePoint_ground (x : K) :
    affinePoint K x ≫ lineStructureMorphism K = 𝟙 _ := by
  change (Spec.map (CommRingCat.ofHom (aeval x).toRingHom) ≫ linePolynomialChart K false) ≫ _ = _
  rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact Polynomial.aeval_C _ c

omit [IsAlgClosed K] [CharZero K] in
private theorem originalAffinePoint_injective : Function.Injective (affinePoint K) := by
  let _ : IsOpenImmersion (lineChartEmbedding K) := lineChartEmbedding_isOpenImmersion K
  intro a b h
  have hc := Spec.map_injective ((cancel_mono (lineChartEmbedding K)).mp h)
  exact (aeval_X a).symm.trans <| (congrArg
    (fun f : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of K ↦ f.hom Polynomial.X) hc).trans
      (aeval_X b)

/-- The original rational normalized component has three pairwise
 distinct actual original special points under the genuine conductor
 pushout. These include the branches of self-nodes. -/
theorem originalNormalizedSpecialPoints_exists_three_of_conductorPushout
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (H : IsPushout (pullback.fst (f (X := X)) (g q)) (v q) (f (X := X)) (g q))
    (sGround : ∀ k, s k ≫ q = 𝟙 _) [Finite (MarkedFamilyIso q q s s)]
    (E : projectiveLine K ≅ N e j) (hE : E.hom ≫ jX e j ≫ q = lineStructureMorphism K) :
    ∃ p r t : FieldPoint (K := K) (N e j),
      p ∈ originalNormalizedSpecialPoints q e s j ∧
      r ∈ originalNormalizedSpecialPoints q e s j ∧
      t ∈ originalNormalizedSpecialPoints q e s j ∧ p ≠ r ∧ p ≠ t ∧ r ≠ t := by
  let p₀ := affinePoint K 0 ≫ E.hom
  let p₁ := affinePoint K 1 ≫ E.hom
  have hp₀ : p₀ ≫ jX e j ≫ q = 𝟙 _ := by
    change (affinePoint K 0 ≫ E.hom) ≫ jX e j ≫ q = _
    rw [Category.assoc, hE]
    exact originalAffinePoint_ground 0
  have hp₁ : p₁ ≫ jX e j ≫ q = 𝟙 _ := by
    change (affinePoint K 1 ≫ E.hom) ≫ jX e j ≫ q = _
    rw [Category.assoc, hE]
    exact originalAffinePoint_ground 1
  have hp₀₁ : p₀ ≠ p₁ := fun huv ↦
    zero_ne_one (originalAffinePoint_injective ((cancel_mono E.hom).mp huv))
  let hPair := originalNormalizedSpecialPoints_not_contained_in_pair_of_conductorPushout q e s j
    hNodal hDim H sGround E hE
  obtain ⟨p, hp, hpOut⟩ := Set.not_subset.mp (hPair p₀ p₁ hp₀₁ hp₀ hp₁)
  have hpp₀ : p ≠ p₀ := fun h ↦ hpOut (by simp [h])
  obtain ⟨r, hr, hrOut⟩ := Set.not_subset.mp (hPair p p₀ hpp₀ hp.1 hp₀)
  have hpr : p ≠ r := fun h ↦ hrOut (by simp [← h])
  obtain ⟨t, ht, htOut⟩ := Set.not_subset.mp (hPair p r hpr hp.1 hr.1)
  exact ⟨p, r, t, hp, hr, ht, hpr, fun h ↦ htOut (by simp [← h]),
    fun h ↦ htOut (by simp [← h])⟩

end WP.AlgebraicGeometry.MarkedCurves

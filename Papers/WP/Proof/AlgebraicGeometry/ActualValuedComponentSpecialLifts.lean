import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentExistsSpecialPoint

/-! Lift individual marked points and singular branches with fixed underlying image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X))

abbrev normComponent (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))

private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
private abbrev E := actualGenericStalkNormalization_componentsIso e q
abbrev toCurve (j : Fin (n + 1)) :=
  Sigma.ι (normComponent e) j ≫ actualReducedCurveComponentNormalizationMap e

theorem finitePointLift {K : Type} [Field K] [IsAlgClosed K]
    {N X : Scheme.{0}} (f : N ⟶ X) [IsFinite f]
    (s : Spec (CommRingCat.of K) ⟶ X) (h : s (IsLocalRing.closedPoint K) ∈ Set.range f) :
    ∃ v : Spec (CommRingCat.of K) ⟶ N, v ≫ f = s := by
  let d := Spec (CommRingCat.of K)
  let p := pullback.snd f s
  let _ : IsFinite p := inferInstanceAs (IsFinite (pullback.snd f s))
  let x := IsLocalRing.closedPoint K
  have hD : Set.univ = ({x} : Set ↥d) := by
    have : Subsingleton ↥d :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
    ext a
    exact ⟨fun _ ↦ Subsingleton.elim a x, fun _ ↦ trivial⟩
  let _ : Finite ↥(pullback f s) := by
    have h := p.finite_preimage_singleton x
    rwa [← hD, Set.preimage_univ, Set.finite_univ_iff] at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨z, _, _⟩ := Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback f s) n x hn
  let a := finiteReducedScheme_rationalPoint p z
  refine ⟨a ≫ pullback.fst f s, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    finiteReducedScheme_rationalPoint_ground, Category.id_comp]

include q in
omit [IsAlgClosed K] [IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
theorem toCurve_range (j : Fin (n + 1)) :
    Set.range (toCurve e j) = (e j).val := by
  let i := actualReducedCurveComponentι (e j)
  let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  let _ : Surjective v := actualIntegralSchemeNormalizationMap_surjective (i ≫ q)
  have hi : Set.range i = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, range_subschemeι]
    rfl
  change Set.range (Sigma.ι (normComponent e) j ≫ actualReducedCurveComponentNormalizationMap e) = _
  rw [actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc]
  change Set.range (i ∘ v) = _
  rw [Set.range_comp, v.surjective.range_eq, Set.image_univ, hi]

theorem marked_lift (hMark : ∀ k, s k ≫ q = 𝟙 _) (j : Fin (n + 1)) (k : Fin m)
    (hx : s k (IsLocalRing.closedPoint K) ∈ (e j).val) :
    ∃ p : originalNormalizedSpecialPoints q e s j, p.val ≫ toCurve e j = s k := by
  let i := actualReducedCurveComponentι (e j)
  let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  have hProj : toCurve e j = v ≫ i := Sigma.ι_comp_desc _ _
  let _ : IsFinite v := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let _ : IsFinite (toCurve e j) := hProj ▸ inferInstanceAs (IsFinite (v ≫ i))
  obtain ⟨p,hp⟩ := finitePointLift (toCurve e j) (s k) ((toCurve_range q e j).symm ▸ hx)
  refine ⟨⟨p, ?_, Or.inr ⟨k,hp⟩⟩, hp⟩
  change p ≫ toCurve e j ≫ q = _
  rw [← Category.assoc, hp, hMark]

set_option maxHeartbeats 1700000 in
-- Compare the two maps to the normalized coproduct while retaining the prescribed point.
theorem branch_lift (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (j : Fin (n + 1)) {x : X} (hxC : x ∈ (e j).val)
    (hx : x ∈ Set.range (actualNodalSingularι q)) :
    ∃ p : originalNormalizedSpecialPoints q e s j,
      (p.val ≫ toCurve e j) (IsLocalRing.closedPoint K) = x := by
  obtain ⟨d,hd⟩ := hx
  obtain ⟨y, hy⟩ := (toCurve_range q e j).symm ▸ hxC
  let z := (E q e).inv (Sigma.ι (normComponent e) j y)
  have hOver : (E q e).hom ≫ actualReducedCurveComponentNormalizationMap e = f :=
    actualGenericStalkNormalization_componentsIso_over e q
  have hz : f z = x := by
    change ((E q e).inv ≫ f) (Sigma.ι (normComponent e) j y) = x
    rw [← hOver, Iso.inv_hom_id_assoc]
    exact hy
  let W := actualNodalNormalizedConductor q
  let p := actualNodalNormalizedConductorMap q ≫ q
  let _ : IsFinite f := actualGenericStalkNormalization_isFinite q e
  let _ : Finite ↥W := actualNodalNormalizedConductor_finite q e hNodal hDim
  let _ : LocallyOfFiniteType p :=
    inferInstanceAs (LocallyOfFiniteType ((pullback.fst f (g q) ≫ f) ≫ q))
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback f (g q)) z d (hz.trans hd.symm)
  let r := finiteReducedScheme_rationalPoint p w
  let u := pullback.fst f (g q) ≫ (E q e).hom
  have hRange : Set.range (r ≫ u) ⊆ Set.range (Sigma.ι (normComponent e) j) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨y, ?_⟩
    change Sigma.ι (normComponent e) j y = (E q e).hom (pullback.fst f (g q) (r a))
    rw [finiteReducedScheme_rationalPoint_apply, hw]
    change Sigma.ι (normComponent e) j y =
      ((E q e).inv ≫ (E q e).hom) (Sigma.ι (normComponent e) j y)
    rw [Iso.inv_hom_id]
    rfl
  let t := IsOpenImmersion.lift (Sigma.ι (normComponent e) j) (r ≫ u) hRange
  have ht : t ≫ Sigma.ι (normComponent e) j = r ≫ u := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨t, ?_, Or.inl ⟨r, ht⟩⟩, ?_⟩
  swap
  · change ((t ≫ Sigma.ι (normComponent e) j ≫ actualReducedCurveComponentNormalizationMap e)
      (IsLocalRing.closedPoint K)) = x
    rw [← Category.assoc, ht, Category.assoc]
    have hu : u ≫ actualReducedCurveComponentNormalizationMap e = pullback.fst f (g q) ≫ f := by
      rw [show u = pullback.fst f (g q) ≫ (E q e).hom from rfl, Category.assoc, hOver]
    rw [hu]
    change f (pullback.fst f (g q) (r (IsLocalRing.closedPoint K))) = x
    rw [finiteReducedScheme_rationalPoint_apply, hw, hz]
  calc
    t ≫ toCurve e j ≫ q = (t ≫ Sigma.ι (normComponent e) j) ≫
        actualReducedCurveComponentNormalizationMap e ≫ q :=
      by simp only [toCurve, Category.assoc]
    _ = (r ≫ u) ≫ actualReducedCurveComponentNormalizationMap e ≫ q := by rw [ht]
    _ = r ≫ p := by
      simp only [u, Category.assoc]
      rw [← Category.assoc (E q e).hom, hOver]
      rfl
    _ = 𝟙 _ := finiteReducedScheme_rationalPoint_ground p w

end WP.AlgebraicGeometry.MarkedCurves.SepTree

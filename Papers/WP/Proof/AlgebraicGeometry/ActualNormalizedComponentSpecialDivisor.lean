import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentCartierConductor
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNormalizedComponentSpecialPointBound

/-! Actual special points of an original normalized component are the
rational points of its finite reduced divisor of branches and marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev jN := Sigma.ι (N e) j
private abbrev nu := actualReducedCurveComponentNormalizationMap e
private abbrev jX := jN e j ≫ nu e
private abbrev d := actualNormalizedComponentConductorι q e j
private abbrev mι (k : Fin m) := pullback.fst (jX e j) (s k)
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev u := pullback.fst (f (X := X)) (actualNodalSingularι q) ≫
  (actualGenericStalkNormalization_componentsIso e q).hom

include q in
omit [IsAlgClosed K] [IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem componentProjection_finite : IsFinite (jX e j) := by
  let i := actualReducedCurveComponentι (e j)
  let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  have hv : jX e j = v ≫ i := Sigma.ι_comp_desc _ _
  let _ : IsFinite v := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  exact hv ▸ inferInstanceAs (IsFinite (v ≫ i))

include q in
omit [IsAlgClosed K] [IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem markFibre_finite (k : Fin m) : Finite ↥(pullback (jX e j) (s k)) := by
  let _ : IsFinite (jX e j) := componentProjection_finite q e j
  let b := pullback.snd (jX e j) (s k)
  let _ : Subsingleton ↥(Spec (CommRingCat.of K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  have h := b.finite_preimage (Set.finite_univ (α := ↥(Spec (CommRingCat.of K))))
  rwa [Set.preimage_univ, Set.finite_univ_iff] at h

/-- The union of the original genuine branch points and pullbacks of
the original marked sections, as a closed subset of the normalization. -/
def actualNormalizedComponentSpecialLocus (hMark : ∀ k, s k ≫ q = 𝟙 _) : Closeds (N e j) := by
  let _ : IsClosedImmersion (d q e j) := inferInstance
  let _ (k : Fin m) : IsClosedImmersion (s k) := isClosedImmersion_of_comp_eq_id q _ (hMark k)
  exact ⟨Set.range (d q e j) ∪ ⋃ k, Set.range (mι e s j k),
    (d q e j).isClosedEmbedding.isClosed_range.union
      (isClosed_iUnion_of_finite fun k ↦ (mι e s j k).isClosedEmbedding.isClosed_range)⟩

/-- The actual finite reduced special subscheme of the original
normalized component. -/
abbrev actualNormalizedComponentSpecialDivisor (hMark : ∀ k, s k ≫ q = 𝟙 _) :=
  (vanishingIdeal (actualNormalizedComponentSpecialLocus q e s j hMark)).subscheme

/-- Its actual morphism into the same normalized component. -/
abbrev actualNormalizedComponentSpecialDivisorι (hMark : ∀ k, s k ≫ q = 𝟙 _) :
    actualNormalizedComponentSpecialDivisor q e s j hMark ⟶ N e j :=
  (vanishingIdeal (actualNormalizedComponentSpecialLocus q e s j hMark)).subschemeι

omit [IsAlgClosed K] in
/-- The actual normalized special subscheme is reduced. -/
theorem actualNormalizedComponentSpecialDivisor_isReduced (hMark : ∀ k, s k ≫ q = 𝟙 _) :
    IsReduced (actualNormalizedComponentSpecialDivisor q e s j hMark) :=
  vanishingIdeal_subscheme_isReduced _

omit [IsAlgClosed K] in
/-- The actual normalized special subscheme has finitely many points. -/
theorem actualNormalizedComponentSpecialDivisor_finite (hMark : ∀ k, s k ≫ q = 𝟙 _)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    Finite ↥(actualNormalizedComponentSpecialDivisor q e s j hMark) := by
  let _ : Finite ↥(actualNormalizedComponentConductor q e j) :=
    actualNormalizedComponentConductor_finite q e j hNodal hDim
  let _ (k : Fin m) : Finite ↥(pullback (jX e j) (s k)) := markFibre_finite q e s j k
  have hRange : (Set.range (actualNormalizedComponentSpecialDivisorι q e s j hMark)).Finite := by
    rw [actualNormalizedComponentSpecialDivisorι, range_subschemeι]
    change (Set.range (d q e j) ∪ ⋃ k, Set.range (mι e s j k)).Finite
    exact (Set.finite_range _).union (Set.finite_iUnion fun _ ↦ Set.finite_range _)
  let δ := actualNormalizedComponentSpecialDivisorι q e s j hMark
  let _ : Finite (Set.range δ) := hRange
  let emb : actualNormalizedComponentSpecialDivisor q e s j hMark → Set.range δ :=
    Set.rangeFactorization δ
  have hEmb : Function.Injective emb := by
    intro x y h
    have hEq : δ x = δ y := congrArg (fun z : Set.range δ ↦ z.val) h
    exact δ.isClosedEmbedding.injective hEq
  exact Finite.of_injective emb hEmb

set_option maxHeartbeats 1850000 in
-- Both directions use actual categorical pullbacks and the reduced closed immersion lift.
omit [IsAlgClosed K] in
/-- A rational point of the original normalization belongs to the
special divisor exactly when it is an original mark or a genuine
branch of the original node conductor. -/
theorem originalNormalizedSpecialPoints_iff_factors_specialDivisor
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (p : Spec (CommRingCat.of K) ⟶ N e j)
    (hp : p ≫ jX e j ≫ q = 𝟙 _) :
    p ∈ originalNormalizedSpecialPoints q e s j ↔
      ∃ t : Spec (CommRingCat.of K) ⟶ actualNormalizedComponentSpecialDivisor q e s j hMark,
        t ≫ actualNormalizedComponentSpecialDivisorι q e s j hMark = p := by
  let δ := actualNormalizedComponentSpecialDivisorι q e s j hMark
  have hδ : Set.range δ = Set.range (d q e j) ∪ ⋃ k, Set.range (mι e s j k) := by
    change Set.range
      (vanishingIdeal (actualNormalizedComponentSpecialLocus q e s j hMark)).subschemeι = _
    rw [range_subschemeι]
    rfl
  let _ : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id (jX e j ≫ q) p hp
  let _ : IsClosedImmersion (d q e j) := inferInstance
  let _ (k : Fin m) : IsClosedImmersion (s k) := isClosedImmersion_of_comp_eq_id q _ (hMark k)
  constructor
  · rintro ⟨_, hpBranch | hpMark⟩
    · obtain ⟨r, hr⟩ := hpBranch
      have hr' : p ≫ jN e j = r ≫ u q e := hr
      let a := pullback.lift p r hr'
      have ha : a ≫ d q e j = p := pullback.lift_fst _ _ _
      apply reducedClosedImmersion_exists_lift_of_range_subset p δ
      rintro y ⟨b, rfl⟩
      rw [hδ]
      exact Or.inl ⟨a b, congrArg (fun w : Spec (CommRingCat.of K) ⟶ N e j ↦ w b) ha⟩
    · obtain ⟨k, hk⟩ := hpMark
      let a := pullback.lift p (𝟙 _) (hk.trans (Category.id_comp _).symm)
      have ha : a ≫ mι e s j k = p := pullback.lift_fst _ _ _
      apply reducedClosedImmersion_exists_lift_of_range_subset p δ
      rintro y ⟨b, rfl⟩
      rw [hδ]
      exact Or.inr (Set.mem_iUnion.mpr
        ⟨k, a b, congrArg (fun w : Spec (CommRingCat.of K) ⟶ N e j ↦ w b) ha⟩)
  · rintro ⟨t, ht⟩
    let x := IsLocalRing.closedPoint K
    have h : p x ∈ Set.range δ :=
      ⟨t x, congrArg (fun w : Spec (CommRingCat.of K) ⟶ N e j ↦ w x) ht⟩
    let _ : Subsingleton ↥(Spec (CommRingCat.of K)) :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
    rw [hδ] at h
    refine ⟨hp, ?_⟩
    rcases h with hBranch | hMarks
    · have hAll : Set.range p ⊆ Set.range (d q e j) := by
        rintro _ ⟨b, rfl⟩
        exact (Subsingleton.elim x b) ▸ hBranch
      obtain ⟨a, ha⟩ := reducedClosedImmersion_exists_lift_of_range_subset p (d q e j) hAll
      let r := a ≫ pullback.snd (jN e j) (u q e)
      refine Or.inl ⟨r, ?_⟩
      change p ≫ jN e j = r ≫ u q e
      rw [← ha, Category.assoc]
      change a ≫ pullback.fst (jN e j) (u q e) ≫ jN e j = r ≫ u q e
      rw [pullback.condition]
      simp only [r, Category.assoc]
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hMarks
      have hAll : Set.range p ⊆ Set.range (mι e s j k) := by
        rintro _ ⟨b, rfl⟩
        exact (Subsingleton.elim x b) ▸ hk
      obtain ⟨a, ha⟩ := reducedClosedImmersion_exists_lift_of_range_subset p (mι e s j k) hAll
      let b := a ≫ pullback.snd (jX e j) (s k)
      have hEq : p ≫ jX e j = b ≫ s k := by
        rw [← ha, Category.assoc, mι, pullback.condition]
        rfl
      have hId : b = 𝟙 _ := by
        have h : (p ≫ jX e j) ≫ q = (b ≫ s k) ≫ q := congrArg (· ≫ q) hEq
        rw [Category.assoc p, Category.assoc b, hMark k, Category.comp_id, hp] at h
        exact h.symm
      exact Or.inr ⟨k, hEq.trans (by rw [hId, Category.id_comp])⟩

set_option maxHeartbeats 1750000 in
-- Use only the exact normalized prime-local normal affine sections.
/-- The genuine branch-and-mark divisor is effective Cartier on the
original normalized component. -/
theorem actualNormalizedComponentSpecialDivisor_effectiveCartier
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) (x : N e j) :
    ∃ (V : (N e j).affineOpens) (a : Γ(N e j, V.val)),
      x ∈ V.val ∧
        (actualNormalizedComponentSpecialDivisorι q e s j hMark).ker.ideal V = Ideal.span {a} ∧
        a ∈ nonZeroDivisorsRight Γ(N e j, V.val) := by
  let A := actualReducedCurveComponent (e j)
  let i := actualReducedCurveComponentι (e j)
  let ν := actualIntegralSchemeNormalizationMap A
  let r := i ≫ q
  have hi : Set.range i = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, range_subschemeι]
    rfl
  have hA : topologicalKrullDim A = 1 :=
    actualNodal_closedComponent_dimension_eq_one q hNodal i (hi.symm ▸ (e j).property)
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite r
  have hN : topologicalKrullDim (N e j) = 1 :=
    actualIntegralCurveNormalization_dimension_eq_one r hA
  let D := actualNormalizedComponentSpecialDivisor q e s j hMark
  let _ : Finite ↥D := actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  let δ := actualNormalizedComponentSpecialDivisorι q e s j hMark
  apply actualFiniteClosedCurveIdeal_effectiveCartier_of_normal_affine_cover (ν ≫ r) δ hN _ x
  intro y
  obtain ⟨U, hU, hy, _⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : A.Opens)) (x := ν y) (by simp)
  let _ : Nonempty U := ⟨⟨ν y, hy⟩⟩
  let B := Γ(A, U)
  let _ : IsFractionRing B A.functionField := functionField_isFractionRing_of_isAffineOpen A U hU
  let _ : IsIntegrallyClosed (integralClosure B A.functionField) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension A.functionField
  exact ⟨⟨ν ⁻¹ᵁ U, hU.preimage ν⟩, hy, IsIntegrallyClosed.of_equiv
    (actualIntegralSchemeNormalization_affineSectionsIso A U hU).symm.commRingCatIsoToRingEquiv⟩

set_option maxHeartbeats 2000000 in
-- The exact point extent uses the actual finite field scheme structure.
/-- The points of the true finite special divisor are in bijection
with the original rational special points on the same component. -/
def actualNormalizedComponentSpecialDivisor_pointEquiv
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) :
    ↥(actualNormalizedComponentSpecialDivisor q e s j hMark) ≃
      originalNormalizedSpecialPoints q e s j := by
  let D := actualNormalizedComponentSpecialDivisor q e s j hMark
  let δ := actualNormalizedComponentSpecialDivisorι q e s j hMark
  let r := δ ≫ jX e j ≫ q
  let _ : IsFinite (jX e j) := componentProjection_finite q e j
  let _ : Finite ↥D := actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  let _ : LocallyOfFiniteType r := inferInstanceAs (LocallyOfFiniteType (δ ≫ jX e j ≫ q))
  let P (x : D) : Spec (CommRingCat.of K) ⟶ N e j := finiteReducedScheme_rationalPoint r x ≫ δ
  have hOver (x : D) : P x ≫ jX e j ≫ q = 𝟙 _ := by
    change (finiteReducedScheme_rationalPoint r x ≫ δ) ≫ _ = _
    rw [Category.assoc]
    exact finiteReducedScheme_rationalPoint_ground r x
  let g (x : D) : originalNormalizedSpecialPoints q e s j :=
    ⟨P x, (originalNormalizedSpecialPoints_iff_factors_specialDivisor q e s j hMark _ (hOver x)).mpr
      ⟨finiteReducedScheme_rationalPoint r x, rfl⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro x y h
    have hP : P x = P y := congrArg Subtype.val h
    have hR : finiteReducedScheme_rationalPoint r x = finiteReducedScheme_rationalPoint r y :=
      (cancel_mono δ).mp hP
    exact (finiteReducedScheme_rationalPoint_apply r x (IsLocalRing.closedPoint K)).symm.trans
      ((congrArg (fun v : Spec (CommRingCat.of K) ⟶ D ↦ v (IsLocalRing.closedPoint K)) hR).trans
        (finiteReducedScheme_rationalPoint_apply r y (IsLocalRing.closedPoint K)))
  · rintro ⟨p, hp⟩
    have hpOver := hp.1
    obtain ⟨t, ht⟩ :=
      (originalNormalizedSpecialPoints_iff_factors_specialDivisor q e s j hMark p hpOver).mp hp
    have htOver : t ≫ r = 𝟙 _ := by
      change t ≫ δ ≫ jX e j ≫ q = _
      rw [← Category.assoc t, ht]
      exact hpOver
    let x := IsLocalRing.closedPoint K
    refine ⟨t x, Subtype.ext ?_⟩
    have hEq : finiteReducedScheme_rationalPoint r (t x) = t :=
      ext_of_apply_closedPoint_eq r (finiteReducedScheme_rationalPoint_ground r (t x)) htOver
        (finiteReducedScheme_rationalPoint_apply r (t x) x)
    change P (t x) = p
    exact (congrArg (· ≫ δ) hEq).trans ht

end WP.AlgebraicGeometry.MarkedCurves

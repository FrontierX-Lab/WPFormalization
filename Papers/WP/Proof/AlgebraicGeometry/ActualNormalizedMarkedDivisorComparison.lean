import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentSpecialDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationSmoothLocus

/-! Pulling a genuine smooth ordered mark to the original normalization
creates a reduced mark. The branch-and-mark divisor is the sum of the
true conductor and these original normalized ordered marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable Scheme.IdealSheafData
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K))

private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev R := Spec (CommRingCat.of K)

set_option maxHeartbeats 1750000 in
-- Place the entire true field point in the original smooth normalization chart.
/-- The actual normalization over a rational smooth point is the
original point itself as a scheme. -/
theorem actualNormalization_pullbackSmoothFieldPoint_isIso
    (s : R (K := K) ⟶ X) (hs : SmoothAt q (s (IsLocalRing.closedPoint K))) :
    IsIso (pullback.snd (f (X := X)) s) := by
  obtain ⟨A, _, i, hi, x, hx, hN⟩ := actualGenericStalkNormalization_smoothAffine_isIso q hs
  let _ : IsOpenImmersion i := hi
  let _ : Subsingleton ↥(R (K := K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  have hRange : Set.range s ⊆ Set.range i := by
    rintro _ ⟨t, rfl⟩
    exact ⟨x, hx.trans (congrArg s (Subsingleton.elim _ _))⟩
  let v := IsOpenImmersion.lift i s hRange
  have hv : v ≫ i = s := IsOpenImmersion.lift_fac _ _ _
  let E := pullbackLeftPullbackSndIso (f (X := X)) i v
  let _ : IsIso (pullback.snd (f (X := X)) i) := hN
  have h := pullbackLeftPullbackSndIso_hom_snd (f (X := X)) i v
  have hIso : IsIso (E.hom ≫ pullback.snd _ _) := h.symm ▸ inferInstanceAs
    (IsIso (pullback.snd (pullback.snd (f (X := X)) i) v))
  have hIso' := IsIso.of_isIso_comp_left E.hom (pullback.snd (f (X := X)) (v ≫ i))
  exact hv ▸ hIso'

variable [CharZero K] [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (R (K := K) ⟶ X)) (j : Fin (n + 1))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev jN := Sigma.ι (N e) j
private abbrev ν := actualReducedCurveComponentNormalizationMap e
private abbrev jX := jN e j ≫ ν e
private abbrev d := actualNormalizedComponentConductorι q e j
private abbrev g := actualNodalSingularι q
private abbrev E := actualGenericStalkNormalization_componentsIso e q
private abbrev u := pullback.fst (f (X := X)) (g q) ≫ (E q e).hom

/-- The actual normalized marked fibre maps into the original
normalized component by the literal Cartesian mark composition. -/
abbrev actualNormalizedComponentMarkι (k : Fin m) := pullback.fst (jX e j) (s k)

set_option maxHeartbeats 1800000 in
-- Express each component mark fibre as an open subscheme of the actual smooth normalization fibre.
/-- The original pullback of a smooth ordered mark to a genuine
normalized component is reduced, including when the fibre is empty. -/
theorem actualNormalizedComponentMark_isReduced (k : Fin m)
    (hSmooth : SmoothAt q (s k (IsLocalRing.closedPoint K))) :
    IsReduced (pullback (jX e j) (s k)) := by
  let _ : IsIso (pullback.snd (f (X := X)) (s k)) :=
    actualNormalization_pullbackSmoothFieldPoint_isIso q (s k) hSmooth
  let _ : IsReduced (pullback (f (X := X)) (s k)) :=
    isReduced_of_isOpenImmersion (pullback.snd (f (X := X)) (s k))
  let a := jN e j ≫ (E q e).inv
  let _ : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (jN e j ≫ (E q e).inv))
  have hOver : (E q e).hom ≫ ν e = f := actualGenericStalkNormalization_componentsIso_over e q
  have ha : a ≫ f = jX e j := by
    change (jN e j ≫ (E q e).inv) ≫ f = _
    rw [Category.assoc, ← hOver, Iso.inv_hom_id_assoc]
  let P := pullback a (pullback.fst (f (X := X)) (s k))
  let _ : IsReduced P := isReduced_of_isOpenImmersion
    (pullback.snd a (pullback.fst (f (X := X)) (s k)))
  let H := pullbackRightPullbackFstIso (f (X := X)) (s k) a
  have h : IsReduced (pullback (a ≫ f) (s k)) := isReduced_of_isOpenImmersion H.inv
  exact ha ▸ h

set_option maxHeartbeats 1800000 in
-- The original singular image of a branch is disjoint from the genuine smooth marks.
/-- The normalized original conductor has disjoint support from the
normalized pullback of every original smooth mark. -/
theorem actualNormalizedConductor_disjoint_smoothMark (k : Fin m)
    (hSmooth : SmoothAt q (s k (IsLocalRing.closedPoint K))) :
    Disjoint (Set.range (d q e j)) (Set.range (actualNormalizedComponentMarkι e s j k)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  let R₀ := pullback.snd (jN e j) (u q e)
  have hAt : d q e j ≫ jX e j = R₀ ≫ pullback.snd f (g q) ≫ g q := by
    change pullback.fst (jN e j) (u q e) ≫ (jN e j ≫ ν e) = _
    rw [← Category.assoc, pullback.condition, Category.assoc]
    change R₀ ≫ (pullback.fst f (g q) ≫ (E q e).hom) ≫ ν e = _
    rw [Category.assoc (pullback.fst f (g q)), actualGenericStalkNormalization_componentsIso_over]
    exact congrArg (R₀ ≫ ·) pullback.condition
  have hSame : s k (pullback.snd (jX e j) (s k) b) = jX e j (d q e j a) := by
    change (pullback.snd (jX e j) (s k) ≫ s k) b = _
    rw [← pullback.condition]
    exact congrArg (jX e j) hb
  have hSing : jX e j (d q e j a) ∈ Set.range (g q) := by
    refine ⟨pullback.snd f (g q) (R₀ a), ?_⟩
    exact (congrArg (fun t : actualNormalizedComponentConductor q e j ⟶ X ↦ t a) hAt).symm
  let _ : Subsingleton ↥(R (K := K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
  rw [← hSame, Subsingleton.elim (pullback.snd (jX e j) (s k) b) (IsLocalRing.closedPoint K),
    actualNodalSingularι_range] at hSing
  exact hSing hSmooth

private theorem reducedClosedImmersion_ker_vanishing {D Y : Scheme.{0}}
    [IsReduced D] (v : D ⟶ Y) [IsClosedImmersion v] :
    vanishingIdeal v.ker.support = v.ker := by
  rw [vanishingIdeal_support]
  ext U : 2
  rw [radical_ideal, v.ker_apply U]
  exact Ideal.radical_eq_iff.mpr
    ((RingHom.ker_isRadical_iff_reduced_of_surjective (v.app_surjective U U.property)).mpr
      inferInstance)

set_option maxHeartbeats 2000000 in
-- All the terms are the original scheme kernels pulled back to the same component.
/-- The special divisor ideal is exactly the intersection of the
actual normalized conductor ideal and the actual preimages of the
original smooth ordered marking ideals. -/
theorem actualNormalizedComponentSpecialDivisor_ideal_eq_inf
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hSmooth : ∀ k, SmoothAt q (s k (IsLocalRing.closedPoint K))) :
    (actualNormalizedComponentSpecialDivisorι q e s j hMark).ker =
      (d q e j).ker ⊓ ⨅ k, (actualNormalizedComponentMarkι e s j k).ker := by
  let _ : IsReduced (actualNormalizedComponentConductor q e j) :=
    actualNormalizedComponentConductor_isReduced q e j hNodal
  let _ : IsClosedImmersion (d q e j) := inferInstance
  let _ (k : Fin m) : IsClosedImmersion (s k) := isClosedImmersion_of_comp_eq_id q _ (hMark k)
  let _ (k : Fin m) : IsReduced (pullback (jX e j) (s k)) :=
    actualNormalizedComponentMark_isReduced q e s j k (hSmooth k)
  let D := (d q e j).ker.support
  let M (k : Fin m) := (actualNormalizedComponentMarkι e s j k).ker.support
  have hD : (D : Set (N e j)) = Set.range (d q e j) := by
    change ((d q e j).ker.support : Set (N e j)) = _
    rw [Scheme.Hom.support_ker, (d q e j).isClosedEmbedding.isClosed_range.closure_eq]
  have hM (k : Fin m) :
      (M k : Set (N e j)) = Set.range (actualNormalizedComponentMarkι e s j k) := by
    change ((actualNormalizedComponentMarkι e s j k).ker.support : Set (N e j)) = _
    rw [Scheme.Hom.support_ker,
      (actualNormalizedComponentMarkι e s j k).isClosedEmbedding.isClosed_range.closure_eq]
  let C : Closeds (N e j) := ⟨⋃ k, (M k : Set (N e j)), isClosed_iUnion_of_finite fun k ↦ (M k).2⟩
  have hC : C = ⨆ k, M k := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact (le_iSup M k) hk
    · apply iSup_le
      exact fun k x hx ↦ Set.mem_iUnion.mpr ⟨k, hx⟩
  have hLocus : actualNormalizedComponentSpecialLocus q e s j hMark = D ⊔ ⨆ k, M k := by
    rw [← hC]
    apply SetLike.coe_injective
    rw [Closeds.coe_sup, hD]
    change Set.range (d q e j) ∪ (⋃ k, Set.range (actualNormalizedComponentMarkι e s j k)) =
      Set.range (d q e j) ∪ ⋃ k, (M k : Set (N e j))
    simp only [hM]
  change (vanishingIdeal (actualNormalizedComponentSpecialLocus q e s j hMark)).subschemeι.ker = _
  rw [ker_subschemeι, hLocus, vanishingIdeal_sup, vanishingIdeal_iSup,
    reducedClosedImmersion_ker_vanishing]
  congr 1
  exact iInf_congr fun k ↦ reducedClosedImmersion_ker_vanishing _

omit [IsReduced X] [AlgebraicGeometry.IsNoetherian X] [CharZero K] [IsProper q] in
/-- The marked ideal on the actual normalized component is the literal
pullback of the original ordered mark ideal. -/
theorem actualNormalizedComponentMark_ideal_eq_comap (k : Fin m) (hMark : s k ≫ q = 𝟙 _) :
    (actualNormalizedComponentMarkι e s j k).ker = (s k).ker.comap (jX e j) := by
  let _ : IsClosedImmersion (s k) := isClosedImmersion_of_comp_eq_id q _ hMark
  exact ker_fst_of_isClosedImmersion (s k) (jX e j)

omit [IsReduced X] [AlgebraicGeometry.IsNoetherian X] [CharZero K] in
private theorem originalNormalizedMarks_disjoint
    (hDisjoint : Pairwise fun k l ↦ Disjoint (Set.range (s k)) (Set.range (s l)))
    {k l : Fin m} (hkl : k ≠ l) :
    Disjoint (Set.range (actualNormalizedComponentMarkι e s j k))
      (Set.range (actualNormalizedComponentMarkι e s j l)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy⟩ ⟨z, hz⟩
  apply Set.disjoint_left.mp (hDisjoint hkl)
    (show jX e j x ∈ Set.range (s k) from ?_)
    (show jX e j x ∈ Set.range (s l) from ?_)
  · refine ⟨pullback.snd (jX e j) (s k) y, ?_⟩
    change (pullback.snd (jX e j) (s k) ≫ s k) y = _
    rw [← pullback.condition]
    exact congrArg (jX e j) hy
  · refine ⟨pullback.snd (jX e j) (s l) z, ?_⟩
    change (pullback.snd (jX e j) (s l) ≫ s l) z = _
    rw [← pullback.condition]
    exact congrArg (jX e j) hz

set_option maxHeartbeats 2000000 in
-- Disjoint actual conductor and mark supports give pairwise coprime original affine ideals.
/-- On every actual normalized affine open, the branch-and-mark divisor
is the product of the conductor and all original ordered marked ideals. -/
theorem actualNormalizedComponentSpecialDivisor_ideal_eq_product
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hSmooth : ∀ k, SmoothAt q (s k (IsLocalRing.closedPoint K)))
    (hDisjoint : Pairwise fun k l ↦ Disjoint (Set.range (s k)) (Set.range (s l)))
    (V : (N e j).affineOpens) :
    (actualNormalizedComponentSpecialDivisorι q e s j hMark).ker.ideal V =
      (d q e j).ker.ideal V * ∏ k, ((s k).ker.comap (jX e j)).ideal V := by
  let _ : IsClosedImmersion (d q e j) := inferInstance
  let _ (k : Fin m) : IsClosedImmersion (s k) := isClosedImmersion_of_comp_eq_id q _ (hMark k)
  let I (k : Option (Fin m)) : (N e j).IdealSheafData :=
    k.elim (d q e j).ker (fun l ↦ (actualNormalizedComponentMarkι e s j l).ker)
  have hDSupp : ((I none).support : Set (N e j)) = Set.range (d q e j) := by
    change ((d q e j).ker.support : Set (N e j)) = _
    rw [Scheme.Hom.support_ker, (d q e j).isClosedEmbedding.isClosed_range.closure_eq]
  have hMSupp (k : Fin m) : ((I (some k)).support : Set (N e j)) =
      Set.range (actualNormalizedComponentMarkι e s j k) := by
    change ((actualNormalizedComponentMarkι e s j k).ker.support : Set (N e j)) = _
    rw [Scheme.Hom.support_ker,
      (actualNormalizedComponentMarkι e s j k).isClosedEmbedding.isClosed_range.closure_eq]
  have hD : Pairwise fun a b : Option (Fin m) ↦
      Disjoint ((I a).support : Set (N e j)) ((I b).support : Set (N e j)) := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some l =>
        rw [hDSupp, hMSupp]
        exact actualNormalizedConductor_disjoint_smoothMark q e s j l (hSmooth l)
    | some k =>
      cases b with
      | none =>
        rw [hMSupp, hDSupp]
        exact (actualNormalizedConductor_disjoint_smoothMark q e s j k (hSmooth k)).symm
      | some l =>
        rw [hMSupp, hMSupp]
        exact originalNormalizedMarks_disjoint e s j hDisjoint (fun h ↦ hab (congrArg some h))
  have hC : (↑(Finset.univ : Finset (Option (Fin m))) : Set (Option (Fin m))).Pairwise
      (fun a b ↦ IsCoprime ((I a).ideal V) ((I b).ideal V)) := by
    intro a _ b _ hab
    have hS : (I a).support ⊓ (I b).support = ⊥ :=
      SetLike.coe_injective (Set.disjoint_iff_inter_eq_empty.mp (hD hab))
    have hJ : I a ⊔ I b = ⊤ := by
      rw [← support_eq_bot_iff, support_sup]
      exact hS
    apply Ideal.isCoprime_iff_sup_eq.mpr
    have hEval := congrArg (fun J : (N e j).IdealSheafData ↦ J.ideal V) hJ
    change (I a).ideal V ⊔ (I b).ideal V = ⊤ at hEval
    exact hEval
  have hP : (∏ a, (I a).ideal V) = ⨅ a, (I a).ideal V := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime hC
  rw [Fintype.prod_option, iInf_option] at hP
  rw [actualNormalizedComponentSpecialDivisor_ideal_eq_inf q e s j hMark hNodal hSmooth,
    ideal_inf, Pi.inf_apply, ideal_iInf, iInf_apply]
  change (I none).ideal V ⊓ (⨅ k, (I (some k)).ideal V) = _
  rw [← hP]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  exact congrArg (·.ideal V)
    (actualNormalizedComponentMark_ideal_eq_comap q e s j k (hMark k))

end WP.AlgebraicGeometry.MarkedCurves

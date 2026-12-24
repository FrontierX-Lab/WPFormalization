import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalNormalizedComponentSpecialPointBound
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationSmoothLocus
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyIso

/-! An original normalized component meeting the true singular scheme
has a genuine conductor branch. In a connected curve, every component
has such a branch if there is more than one component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))

private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
private abbrev E := actualGenericStalkNormalization_componentsIso e q
private abbrev jX (j : Fin (n + 1)) :=
  Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e

include q in
omit [IsAlgClosed K] [IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem normalizedProjection_range (j : Fin (n + 1)) :
    Set.range (jX e j) = (e j).val := by
  let i := actualReducedCurveComponentι (e j)
  let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  let _ : Surjective v := actualIntegralSchemeNormalizationMap_surjective (i ≫ q)
  have hi : Set.range i = (e j).val := by
    change Set.range (actualReducedCurveComponentι (e j)) = _
    rw [actualReducedCurveComponentι, range_subschemeι]
    rfl
  change Set.range (Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e) = _
  rw [actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc]
  change Set.range (i ∘ v) = _
  rw [Set.range_comp, v.surjective.range_eq, Set.image_univ, hi]

set_option maxHeartbeats 1700000 in
-- Read the rational branch in the genuine finite conductor over the selected component.
/-- A singular point on the chosen component gives an actual rational
special point of that normalized component. -/
theorem originalNormalizedSpecialPoints_nonempty_of_meets_singular
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (j : Fin (n + 1))
    (hx : ((e j).val ∩ Set.range (actualNodalSingularι q)).Nonempty) :
    (originalNormalizedSpecialPoints q e s j).Nonempty := by
  obtain ⟨x, hxC, d, hd⟩ := hx
  obtain ⟨y, hy⟩ := (normalizedProjection_range q e j).symm ▸ hxC
  let z := (E q e).inv (Sigma.ι (N e) j y)
  have hOver : (E q e).hom ≫ actualReducedCurveComponentNormalizationMap e = f :=
    actualGenericStalkNormalization_componentsIso_over e q
  have hz : f z = x := by
    change ((E q e).inv ≫ f) (Sigma.ι (N e) j y) = x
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
  have hRange : Set.range (r ≫ u) ⊆ Set.range (Sigma.ι (N e) j) := by
    rintro _ ⟨a, rfl⟩
    refine ⟨y, ?_⟩
    change Sigma.ι (N e) j y = (E q e).hom (pullback.fst f (g q) (r a))
    rw [finiteReducedScheme_rationalPoint_apply, hw]
    change Sigma.ι (N e) j y = ((E q e).inv ≫ (E q e).hom) (Sigma.ι (N e) j y)
    rw [Iso.inv_hom_id]
    rfl
  let t := IsOpenImmersion.lift (Sigma.ι (N e) j) (r ≫ u) hRange
  have ht : t ≫ Sigma.ι (N e) j = r ≫ u := IsOpenImmersion.lift_fac _ _ _
  refine ⟨t, ⟨?_, Or.inl ⟨r, ht⟩⟩⟩
  calc
    t ≫ jX e j ≫ q = (t ≫ Sigma.ι (N e) j) ≫ actualReducedCurveComponentNormalizationMap e ≫ q :=
      by simp only [jX, Category.assoc]
    _ = (r ≫ u) ≫ actualReducedCurveComponentNormalizationMap e ≫ q := by rw [ht]
    _ = r ≫ p := by
      simp only [u, Category.assoc]
      rw [← Category.assoc (E q e).hom, hOver]
      rfl
    _ = 𝟙 _ := finiteReducedScheme_rationalPoint_ground p w

omit [IsAlgClosed K] in
/-- An intersection of two distinct original normalized components lies
on the true original singular scheme. -/
theorem actualDistinctCurveComponents_inter_subset_singular (j k : Fin (n + 1)) (h : j ≠ k) :
    (e j).val ∩ (e k).val ⊆ Set.range (actualNodalSingularι q) := by
  rintro x ⟨hj, hk⟩
  by_contra hNot
  obtain ⟨y, hy⟩ := (normalizedProjection_range q e j).symm ▸ hj
  obtain ⟨z, hz⟩ := (normalizedProjection_range q e k).symm ▸ hk
  let a := Sigma.ι (N e) j y
  let b := Sigma.ι (N e) k z
  have readout (t : actualReducedCurveComponentNormalization e) :
      f ((E q e).inv t) = actualReducedCurveComponentNormalizationMap e t := by
    change ((E q e).inv ≫ f) t = _
    have hOver : (E q e).hom ≫ actualReducedCurveComponentNormalizationMap e = f :=
      actualGenericStalkNormalization_componentsIso_over e q
    rw [← hOver, Iso.inv_hom_id_assoc]
  have ha : f ((E q e).inv a) = x := (readout a).trans hy
  have hb : f ((E q e).inv b) = x := (readout b).trans hz
  have hInj : Set.InjOn f (f ⁻¹' (Set.range (g q))ᶜ) :=
    actualGenericStalkNormalization_injOn_off_singular q
  have hEq := hInj
    (show f ((E q e).inv a) ∉ Set.range (g q) from ha.symm ▸ hNot)
    (show f ((E q e).inv b) ∉ Set.range (g q) from hb.symm ▸ hNot)
    (ha.trans hb.symm)
  have hab : a = b := (E q e).inv.isOpenEmbedding.injective hEq
  exact h (Sigma.mk.inj_iff.mp ((sigmaι_eq_iff (N e) j k y z).mp hab)).1

omit [IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem connectedComponent_meets_another [PreconnectedSpace X]
    (j : Fin (n + 1)) (hNum : 0 < n) :
    ∃ k : Fin (n + 1), j ≠ k ∧ ((e j).val ∩ (e k).val).Nonempty := by
  classical
  by_contra hNo
  have hEmpty (k : Fin (n + 1)) (hk : j ≠ k) : ¬ ((e j).val ∩ (e k).val).Nonempty :=
    fun h ↦ hNo ⟨k, hk, h⟩
  let C : Set X := ⋃ k : {k : Fin (n + 1) // j ≠ k}, (e k).val
  have hClosed : IsClosed C :=
    isClosed_iUnion_of_finite fun k ↦ isClosed_of_mem_irreducibleComponents _ (e k).property
  have hC : C = (e j).valᶜ := by
    ext x
    simp only [C, Set.mem_iUnion, Set.mem_compl_iff, Subtype.exists]
    constructor
    · rintro ⟨k, hk, hxk⟩ hxj
      exact hEmpty k hk ⟨x, hxj, hxk⟩
    · intro hx
      have hAll : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨T, hT, hxT⟩ := hAll
      obtain ⟨k, hk⟩ := e.surjective ⟨T, hT⟩
      have hMem : x ∈ (e k).val := by rwa [hk]
      exact ⟨k, fun h ↦ hx (h.symm ▸ hMem), hMem⟩
  have hOpen : IsOpen (e j).val := by
    rw [hC] at hClosed
    exact isClosed_compl_iff.mp hClosed
  have hWhole := IsClopen.eq_univ
    ⟨isClosed_of_mem_irreducibleComponents _ (e j).property, hOpen⟩ (e j).property.1.nonempty
  let _ : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨k, hk⟩ := exists_ne j
  exact hEmpty k hk.symm (by simpa only [hWhole, Set.univ_inter] using (e k).property.1.nonempty)

/-- Every actual normalized component of a connected original nodal
curve with several components has a true special point. -/
theorem originalNormalizedSpecialPoints_nonempty_of_multiple_components [PreconnectedSpace X]
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (j : Fin (n + 1))
    (hNum : 0 < n) :
    (originalNormalizedSpecialPoints q e s j).Nonempty := by
  obtain ⟨k, hk, x, hx₁, hx₂⟩ := connectedComponent_meets_another e j hNum
  exact originalNormalizedSpecialPoints_nonempty_of_meets_singular q e s hNodal hDim j
    ⟨x, hx₁, actualDistinctCurveComponents_inter_subset_singular q e j k hk ⟨hx₁, hx₂⟩⟩

omit [IsReduced X] [AlgebraicGeometry.IsNoetherian X] in
private theorem soleComponent_range (hOne : n = 0) (j : Fin (n + 1)) :
    (e j).val = Set.univ := by
  subst n
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
  obtain ⟨Y, hY, hxY⟩ := hx
  obtain ⟨k, hk⟩ := e.surjective ⟨Y, hY⟩
  have hk' : k = j := Fin.ext (by have h₁ := k.isLt; have h₂ := j.isLt; omega)
  rw [hk'] at hk
  exact (congrArg Subtype.val hk).symm ▸ hxY

/-- On a curve with one irreducible component, an original ordered
section gives a genuine special point of its normalization. -/
theorem originalNormalizedSpecialPoints_nonempty_of_unique_component_and_mark
    (hOne : n = 0) (j : Fin (n + 1)) (k : Fin m) (hk : s k ≫ q = 𝟙 _) :
    (originalNormalizedSpecialPoints q e s j).Nonempty := by
  let i := actualReducedCurveComponentι (e j)
  let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  have hProj : jX e j = v ≫ i := Sigma.ι_comp_desc _ _
  let _ : IsFinite v := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let _ : IsFinite (jX e j) := hProj ▸ inferInstanceAs (IsFinite (v ≫ i))
  let _ : Surjective (jX e j) := ⟨Set.range_eq_univ.mp
    ((normalizedProjection_range q e j).trans (soleComponent_range e hOne j))⟩
  obtain ⟨p, hp⟩ := actualFiniteSurjective_lift_fieldPoint (jX e j) (s k)
  refine ⟨p, ⟨?_, Or.inr ⟨k, hp⟩⟩⟩
  rwa [← Category.assoc, hp]

set_option maxHeartbeats 1800000 in
-- Use genuine smooth affine normalization comparisons at every original point.
include q in
omit [IsAlgClosed K] [CharZero K] [LocallyOfFiniteType q] in
/-- If the original nodal scheme has empty singular locus, its
original global normalization is an isomorphism. -/
theorem actualGenericStalkNormalization_isIso_of_empty_singular
    (hEmpty : Set.range (actualNodalSingularι q) = ∅) :
    IsIso (f (X := X)) := by
  have hs (x : X) : SmoothAt q x := by
    by_contra hn
    have hx : x ∈ Set.range (actualNodalSingularι q) := by
      rwa [actualNodalSingularι_range]
    rwa [hEmpty] at hx
  choose A r i hi y hy hIso using
    fun x ↦ actualGenericStalkNormalization_smoothAffine_isIso q (hs x)
  let C : X.OpenCover := Scheme.Cover.mkOfCovers X (fun x ↦ Spec (CommRingCat.of (A x))) i
    (fun x ↦ ⟨x, y x, hy x⟩) hi
  exact IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme) C hIso

include q in
omit [IsAlgClosed K] in
/-- On a one-component original smooth field curve the normalized
component projection itself is an isomorphism. -/
theorem actualSoleNormalizedComponent_isIso_of_empty_singular
    (hOne : n = 0) (j : Fin (n + 1)) (hEmpty : Set.range (actualNodalSingularι q) = ∅) :
    IsIso (jX e j) := by
  let _ : IsIso (f (X := X)) := actualGenericStalkNormalization_isIso_of_empty_singular q hEmpty
  let _ : Surjective (Sigma.ι (N e) j) := ⟨fun x ↦ by
    obtain ⟨k, y, hy⟩ := (sigmaOpenCover (N e)).exists_eq x
    have hk : k = j := Fin.ext (by have h₁ := k.isLt; have h₂ := j.isLt; omega)
    subst k
    exact ⟨y, hy⟩⟩
  let _ : IsIso (Sigma.ι (N e) j) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  have hOver : (E q e).hom ≫ actualReducedCurveComponentNormalizationMap e = f :=
    actualGenericStalkNormalization_componentsIso_over e q
  have hProj : Sigma.ι (N e) j ≫ (E q e).inv ≫ f = jX e j := by
    rw [← hOver, Iso.inv_hom_id_assoc]
  let _ : IsIso (Sigma.ι (N e) j ≫ (E q e).inv ≫ f) := inferInstance
  exact hProj ▸ inferInstanceAs (IsIso (Sigma.ι (N e) j ≫ (E q e).inv ≫ f))

set_option maxHeartbeats 1700000 in
-- Compare true structure-sheaf cohomology over the original field.
/-- An actual normalized genus-one component in the stable range has
a true special point on the original connected nodal marked curve. -/
theorem originalNormalizedSpecialPoints_nonempty_of_genus_one [PreconnectedSpace X]
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) (j : Fin (n + 1))
    (hMark : ∀ k, s k ≫ q = 𝟙 _) {genus : ℕ} (hRange : 2 < 2 * genus + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = genus)
    (hOne : Module.finrank K (nativeStructureCohomology (jX e j ≫ q) 1) = 1) :
    (originalNormalizedSpecialPoints q e s j).Nonempty := by
  by_cases hComponents : 0 < n
  · exact originalNormalizedSpecialPoints_nonempty_of_multiple_components q e s hNodal hDim j
      hComponents
  have hn : n = 0 := Nat.eq_zero_of_not_pos hComponents
  cases m with
  | succ m =>
    exact originalNormalizedSpecialPoints_nonempty_of_unique_component_and_mark
      q e s hn j 0 (hMark 0)
  | zero =>
    by_contra hs
    have hEmpty : Set.range (actualNodalSingularι q) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hs
      exact originalNormalizedSpecialPoints_nonempty_of_meets_singular q e s hNodal hDim j
        ⟨x, by rw [soleComponent_range e hn j]; trivial, hx⟩
    let _ : IsIso (jX e j) := actualSoleNormalizedComponent_isIso_of_empty_singular q e hn j hEmpty
    have hRank := (nativeStructureCohomologyIso (jX e j ≫ q) q (asIso (jX e j)) rfl 1).finrank_eq
    omega

end WP.AlgebraicGeometry.MarkedCurves

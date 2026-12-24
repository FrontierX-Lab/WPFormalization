import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies
import Papers.WP.Proof.AlgebraicGeometry.RelativeEtaleMarkedSectionIdeal

/-! Standard smooth relative line charts near an actual rational mark in an affine field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (ε : A →ₐ[K] K)

private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap K A))
private abbrev x : PrimeSpectrum A := ⟨RingHom.ker ε.toRingHom, RingHom.ker_isPrime ε.toRingHom⟩

/-- The actual smooth fibre neighbourhood of the rational mark contains an
original principal open with a smooth map of relative dimension one. -/
theorem actualSmoothFieldMark_principalChart
    (h : WP.Geometry.Prestable.SmoothAt (f (K := K) (A := A)) (x ε)) :
    ∃ d : A, ε d ≠ 0 ∧ SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away d)))) := by
  obtain ⟨Z, j, hj, z, hz, hSmooth⟩ := h
  let : IsOpenImmersion j := hj
  have hx : x ε ∈ Set.range j := ⟨z, hz⟩
  obtain ⟨_, ⟨d, rfl⟩, hd, hSub⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := A)).exists_subset_of_mem_open
      hx j.isOpenEmbedding.isOpen_range
  let D := Localization.Away d
  let i := Spec.map (CommRingCat.ofHom (algebraMap A D))
  let : IsOpenImmersion i := IsOpenImmersion.of_isLocalization d
  have hi : Set.range i ⊆ Set.range j := by
    change Set.range (PrimeSpectrum.comap (algebraMap A D)) ⊆ _
    rw [PrimeSpectrum.localization_away_comap_range D d]
    exact hSub
  let k := IsOpenImmersion.lift j i hi
  have hk : k ≫ j = i := IsOpenImmersion.lift_fac _ _ _
  let : IsOpenImmersion (k ≫ j) := hk.symm ▸ (inferInstance : IsOpenImmersion i)
  let : IsOpenImmersion k := IsOpenImmersion.of_comp k j
  have hs : SmoothOfRelativeDimension 1 (k ≫ j ≫ f) :=
    HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1) k (j ≫ f) hSmooth
  refine ⟨d, hd, ?_⟩
  rw [← Category.assoc, hk] at hs
  have hComp : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K D)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap A D)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A)) = _
    rw [← Spec.map_comp]
    rfl
  exact hComp ▸ hs

/-- A rational point in that smooth fibre has an iterated principal chart in
which the actual affine ground ring map is standard smooth of relative dimension one. -/
theorem actualSmoothFieldMark_standardAffineChart
    (h : WP.Geometry.Prestable.SmoothAt (f (K := K) (A := A)) (x ε)) :
    ∃ d : A, ε d ≠ 0 ∧ let D := Localization.Away d
      ∃ (q : D →ₐ[K] K) (c : D), q c ≠ 0 ∧ q.comp (IsScalarTower.toAlgHom K A D) = ε ∧
        RingHom.ker q.toRingHom = (RingHom.ker ε.toRingHom).map (algebraMap A D) ∧
        Algebra.IsStandardSmoothOfRelativeDimension 1 K (Localization.Away c) := by
  obtain ⟨d, hd, hD⟩ := actualSmoothFieldMark_principalChart ε h
  let D := Localization.Away d
  have hUnit (a : Submonoid.powers d) : IsUnit (ε a) := by
    rcases a with ⟨a, n, rfl⟩
    change IsUnit (ε (d ^ n))
    rw [map_pow]
    exact IsUnit.pow n (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨q, hq, hKer⟩ := relativeNodeSectionLocalization_exists (F := D) ε (Submonoid.powers d) hUnit
  have hloc := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
    (φ := CommRingCat.ofHom (algebraMap K D))).mp hD
  obtain ⟨s, hs, hss⟩ := hloc
  have hn : ∃ c ∈ s, q c ≠ 0 := by
    by_contra! H
    have hm : Ideal.span s ≤ RingHom.ker q.toRingHom := Ideal.span_le.mpr fun c hc => H c hc
    rw [hs] at hm
    exact (RingHom.ker_isPrime q.toRingHom).ne_top (top_unique hm)
  obtain ⟨c, hc, hqC⟩ := hn
  refine ⟨d, hd, q, c, hqC, ?_, hKer, ?_⟩
  · exact AlgHom.ext hq
  · exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mp (hss c hc)

end WP.AlgebraicGeometry

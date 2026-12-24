import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizedEtale

/-! A one-dimensional finite type Dedekind domain in characteristic zero is smooth. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial IsLocalRing

variable {K D : Type} [Field K] [CharZero K] [CommRing D] [IsDedekindDomain D]
    [Algebra K D] [Algebra.FiniteType K D]

theorem dedekind_smooth_open (g : K[X] →ₐ[K] D) (hg : Function.Injective g)
    (m : Ideal D) [m.IsMaximal] :
    ∃ f ∉ m, SmoothOfRelativeDimension 1 (Spec.algebraMap K (Localization.Away f)) := by
  obtain ⟨t, ht, hm, he⟩ := dedekind_parameter m (maximal_nonzero g hg m)
  let h := aeval (R := K) t
  let _ := h.toRingHom.toAlgebra
  have : IsScalarTower K K[X] D := IsScalarTower.of_algebraMap_eq (fun c => (h.commutes c).symm)
  have : Algebra.FiniteType K[X] D :=
    Algebra.FiniteType.of_restrictScalars_finiteType K K[X] D
  have hv : algebraMap K[X] D X = t := aeval_X t
  obtain ⟨f, hf, hu⟩ := parameter_etale (K := K) m (parameter_injective m ht hm)
    (by rw [hv]; exact he)
  let A := Localization.Away f
  have : IsScalarTower K K[X] A := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply K D A, IsScalarTower.algebraMap_apply K K[X] D,
      IsScalarTower.algebraMap_apply K[X] D A]
  have : Etale (Spec.algebraMap K[X] A) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hu)
  have : SmoothOfRelativeDimension 1 (Spec.algebraMap K K[X]) := by
    have hp : Algebra.IsStandardSmoothOfRelativeDimension 1 K K[X] :=
      Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
        (MvPolynomial.uniqueAlgEquiv K (Fin 1))
    apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr hp)
  have hh : Spec.algebraMap K A = Spec.algebraMap K[X] A ≫ Spec.algebraMap K K[X] := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K K[X] A))
  refine ⟨f, hf, ?_⟩
  rw [hh]
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
    (Spec.algebraMap K[X] A ≫ Spec.algebraMap K K[X]))

theorem dedekind_smooth (g : K[X] →ₐ[K] D) (hg : Function.Injective g) :
    SmoothOfRelativeDimension 1 (Spec.algebraMap K D) := by
  let q := Spec.algebraMap K D
  have hs (x : Spec (CommRingCat.of D)) : SmoothAt q x := by
    obtain ⟨m, hm, hl⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
    obtain ⟨f, hf, hu⟩ := dedekind_smooth_open g hg m
    let A := Localization.Away f
    let i := Spec.algebraMap D A
    have : IsOpenImmersion i := IsOpenImmersion.of_isLocalization f
    have he : i ≫ q = Spec.algebraMap K A := by
      unfold i q Spec.algebraMap
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K D A).symm)
    have hx : x ∈ Set.range i := by
      change x ∈ Set.range (PrimeSpectrum.comap (algebraMap D A))
      rw [PrimeSpectrum.localization_away_comap_range A f]
      exact fun h => hf (hl h)
    obtain ⟨u, hu'⟩ := hx
    exact ⟨_, i, inferInstance, u, hu', he.symm ▸ hu⟩
  choose T i hi y hy h using hs
  let U : (Spec (CommRingCat.of D)).OpenCover := Scheme.Cover.mkOfCovers _ T i
    (fun x => ⟨x, y x, hy x⟩) hi
  exact IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension 1) U h

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover

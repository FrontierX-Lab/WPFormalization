import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizedEtale

/-! A nonzero obstruction implies smoothness at the original closed point.
In particular there are no obstructions at nodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable


open IntegralCover ActualRelativeCanonicalModuleFrame

section
open Polynomial IsLocalRing

variable {K D : Type} [Field K] [CharZero K] [CommRing D] [IsDomain D]
    [Algebra K D] [Algebra.FiniteType K D]

theorem parameter_smooth_open (m : Ideal D) [m.IsMaximal] (t : D) (ht : t ≠ 0)
    (he' : m = Ideal.span {t}) :
    ∃ f ∉ m, SmoothOfRelativeDimension 1 (Spec.algebraMap K (Localization.Away f)) := by
  have hm : t ∈ m := by rw [he']; exact Ideal.subset_span (Set.mem_singleton _)
  have he : Ideal.span {algebraMap D (Localization.AtPrime m) t} =
      maximalIdeal (Localization.AtPrime m) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m (Localization.AtPrime m)]
    have hmap := congrArg (Ideal.map (algebraMap D (Localization.AtPrime m))) he'
    rw [Ideal.map_span, Set.image_singleton] at hmap
    exact hmap.symm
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

end

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g n r : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n) (p : pt K ⟶ F.prestable.curve)
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

set_option maxHeartbeats 1500000 in
-- Transport the étale parameter chart through the actual affine-open immersion.
theorem smooth_exception (hp : p ≫ q = 𝟙 _) (a : pointed F p (r + 1) ⟶ power F 1)
    (hr : 2 < 2 * g + n) (hr' : 0 < r) (ha : a ≠ 0) :
    SmoothAt q (p (IsLocalRing.closedPoint K)) := by
  let _ : IsProper q := F.prestable.proper
  let _ : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id q p hp
  obtain ⟨i,V,hV,hz,hd,h,s,hu⟩ := integral_exception F p a hr hr' ha
  let D := Γ(X,V)
  let _ : Algebra K D := (affineGroundConstants q V).hom.toAlgebra
  have hc : hV.fromSpec ≫ q = Spec.algebraMap K D := by
    change hV.fromSpec ≫ q = Spec.map (affineGroundConstants q V)
    rw [← specPreimage_affineGroundConstants hV, Spec.map_preimage]
  let _ : LocallyOfFiniteType (Spec.algebraMap K D) := by rw [← hc]; infer_instance
  let _ : Algebra.FiniteType K D := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      (inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap K D))))
  let z := p (IsLocalRing.closedPoint K)
  let x := hV.primeIdealOf ⟨z,hz⟩
  have hx : hV.fromSpec x = z := hV.fromSpec_primeIdealOf _
  have hcl : IsClosed ({z} : Set X) := by
    rw [show ({z} : Set X) = p '' {IsLocalRing.closedPoint K} from
      Set.image_singleton.symm]
    exact p.isClosedEmbedding.isClosedMap _ isClosed_singleton
  have hm : x.asIdeal.IsMaximal := by
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp
    have he : hV.fromSpec ⁻¹' {z} = {x} := by
      ext t
      change hV.fromSpec t = z ↔ t = x
      rw [← hx, hV.fromSpec.isOpenEmbedding.injective.eq_iff]
    rw [← he]
    exact hcl.preimage hV.fromSpec.continuous
  obtain ⟨hrg,hke⟩ := point_cartier F p a h s hu
  have hy : x.asIdeal = RingHom.ker (p.app V).hom := by
    ext t
    apply not_iff_not.mp
    rw [← point_open F p t]
    change x ∈ PrimeSpectrum.basicOpen t ↔ z ∈ (X).basicOpen t
    rw [← hV.fromSpec_preimage_basicOpen]
    change hV.fromSpec x ∈ (X).basicOpen t ↔ _
    rw [hx]
  obtain ⟨f,hf,he⟩ := parameter_smooth_open (K := K) x.asIdeal _ hrg.ne_zero (hy.trans hke)
  let T := Localization.Away f
  let j := Spec.algebraMap D T
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization f
  have hmem : x ∈ Set.range j := by
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap D T))
    rw [PrimeSpectrum.localization_away_comap_range T f]
    exact hf
  obtain ⟨y,hy'⟩ := hmem
  have hj : (j ≫ hV.fromSpec) ≫ q = Spec.algebraMap K T := by
    rw [Category.assoc, hc]
    unfold j Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K D T).symm)
  exact ⟨_,j ≫ hV.fromSpec,inferInstance,y,by rw [Scheme.Hom.comp_apply,hy']; exact hx,
    hj.symm ▸ he⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

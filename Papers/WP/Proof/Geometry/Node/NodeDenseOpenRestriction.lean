import Papers.WP.Proof.Geometry.Node.NodeIntegralClosureSpec
import Papers.WP.Proof.Geometry.Node.NodeSeparatorLocalization
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Polynomial.Ideal

/-! The actual branch map is an isomorphism on the dense principal open
D(X+Y), proved for the genuine scheme restriction via Mathlib's Arrow iso.
No irreducibility-dependent birational predicate is used. -/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

variable (K : Type*) [CommRing K] [IsDomain K]

def separatorLocalizedSpecIso :
    Spec (CommRingCat.of (Localization.Away (branchInclusion K (xClass K + yClass K)))) ≅
      Spec (CommRingCat.of (Localization.Away (xClass K + yClass K))) :=
  Scheme.Spec.mapIso (separatorLocalizationEquiv K).toCommRingCatIso.op

theorem separatorLocalizedSpecIso_hom : (separatorLocalizedSpecIso K).hom =
    Spec.map (CommRingCat.ofHom (Localization.awayMap (branchInclusion K).toRingHom
      (xClass K + yClass K))) := rfl

/-- This is the actual `Scheme.Hom.morphismRestrict` of the original map. -/
theorem branchMorphism_restrict_separator_isIso :
    IsIso (branchMorphism K ∣_ PrimeSpectrum.basicOpen (xClass K + yClass K)) := by
  have h : IsIso (Spec.map (CommRingCat.ofHom
      (Localization.awayMap (branchInclusion K).toRingHom (xClass K + yClass K)))) := by
    rw [← separatorLocalizedSpecIso_hom K]
    infer_instance
  exact (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    (SpecMapRestrictBasicOpenIso (CommRingCat.ofHom (branchInclusion K).toRingHom)
      (xClass K + yClass K))).mpr h

theorem separator_basicOpen_dense :
    Dense (PrimeSpectrum.basicOpen (xClass K + yClass K) :
      Set (PrimeSpectrum (CoordinateRing K))) := by
  have hm : Submonoid.powers (xClass K + yClass K) ≤ (CoordinateRing K)⁰ := by
    rintro _ ⟨n, rfl⟩
    exact pow_mem (separator_regular K) n
  have hi := IsLocalization.injective (Localization.Away (xClass K + yClass K)) hm
  have hd := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    (algebraMap (CoordinateRing K) (Localization.Away (xClass K + yClass K)))).mpr
    (by
      intro a ha
      have hz : a = 0 := hi (by simpa only [map_zero] using RingHom.mem_ker.mp ha)
      simpa only [hz] using (nilradical (CoordinateRing K)).zero_mem)
  rw [DenseRange, PrimeSpectrum.localization_away_comap_range
    (Localization.Away (xClass K + yClass K)) (xClass K + yClass K)] at hd
  exact hd

theorem separator_basicOpen_preimage :
    branchMorphism K ⁻¹ᵁ PrimeSpectrum.basicOpen (xClass K + yClass K) =
      PrimeSpectrum.basicOpen ((X, X) : BranchProduct K) := by
  change PrimeSpectrum.basicOpen (branchInclusion K (xClass K + yClass K)) = _
  rw [map_add, branchInclusion_x, branchInclusion_y]
  congr 1
  apply Prod.ext <;> simp

theorem complexBranchMorphism_restrict_separator_isIso :
    IsIso (branchMorphism ℂ ∣_ PrimeSpectrum.basicOpen (xClass ℂ + yClass ℂ)) :=
  branchMorphism_restrict_separator_isIso ℂ

theorem complex_separator_basicOpen_dense :
    Dense (PrimeSpectrum.basicOpen (xClass ℂ + yClass ℂ) :
      Set (PrimeSpectrum (CoordinateRing ℂ))) := separator_basicOpen_dense ℂ

section Field
variable (L : Type*) [Field L]

private theorem polynomial_prime_X (J : Ideal L[X]) (hJ : J.IsPrime) (hX : X ∈ J) :
    J = RingHom.ker (atOrigin L) := by
  have hm := RingHom.ker_isMaximal_of_surjective (atOrigin L)
    (fun c => ⟨C c, by simp⟩)
  apply (hm.eq_of_le hJ.ne_top ?_).symm
  change RingHom.ker (Polynomial.constantCoeff : L[X] →+* L) ≤ J
  rw [Polynomial.ker_constantCoeff]
  apply Ideal.span_le.mpr
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  exact hX

theorem separator_mem_prime_iff_origin (p : PrimeSpectrum (CoordinateRing L)) :
    xClass L + yClass L ∈ p.asIdeal ↔ p = nodeOrigin L := by
  constructor
  · intro hs
    obtain ⟨q, hq⟩ := (branch_ringHomIntegral L).comap_surjective
      (branchInclusion_injective L) p
    have hsq : branchInclusion L (xClass L + yClass L) ∈ q.asIdeal := by
      change xClass L + yClass L ∈ (PrimeSpectrum.comap (branchInclusion L).toRingHom q).asIdeal
      rw [hq]
      exact hs
    rw [map_add, branchInclusion_x, branchInclusion_y] at hsq
    rcases (Ideal.ideal_prod_prime q.asIdeal).mp q.isPrime with
      ⟨J, hJp, hJ⟩ | ⟨J, hJp, hJ⟩
    · have hX : X ∈ J := by simpa [hJ] using hsq
      have he : q = leftOrigin L := by
        apply PrimeSpectrum.ext
        rw [hJ, polynomial_prime_X L J hJp hX, leftOrigin_asIdeal]
      rw [← hq, he, comap_leftOrigin]
    · have hX : X ∈ J := by simpa [hJ] using hsq
      have he : q = rightOrigin L := by
        apply PrimeSpectrum.ext
        rw [hJ, polynomial_prime_X L J hJp hX, rightOrigin_asIdeal]
      rw [← hq, he, comap_rightOrigin]
  · rintro rfl
    change nodeResidue L (xClass L + yClass L) = 0
    simp

theorem separator_basicOpen_eq_compl_origin :
    (PrimeSpectrum.basicOpen (xClass L + yClass L) : Set (PrimeSpectrum (CoordinateRing L))) =
      {nodeOrigin L}ᶜ := by
  ext p
  exact not_congr (separator_mem_prime_iff_origin L p)

theorem canonicalClosureMorphism_restrict_separator_isIso :
    IsIso (canonicalClosureMorphism L ∣_ PrimeSpectrum.basicOpen (xClass L + yClass L)) := by
  let U : (Spec (CommRingCat.of (CoordinateRing L))).Opens :=
    PrimeSpectrum.basicOpen (xClass L + yClass L)
  change IsIso (canonicalClosureMorphism L ∣_ U)
  rw [canonicalClosureMorphism_eq, morphismRestrict_comp]
  let : IsIso ((branchClosureSpecIso L).inv ∣_ (branchMorphism L ⁻¹ᵁ U)) := inferInstance
  let : IsIso (branchMorphism L ∣_ U) := branchMorphism_restrict_separator_isIso L
  exact ((asIso ((branchClosureSpecIso L).inv ∣_ (branchMorphism L ⁻¹ᵁ U))) ≪≫
    asIso (branchMorphism L ∣_ U)).isIso_hom

end Field
end WP.Geometry.NodeNormalization

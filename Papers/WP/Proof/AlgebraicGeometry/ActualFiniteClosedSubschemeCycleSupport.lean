import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteClosedSubschemeCycle
import Mathlib.RingTheory.HopkinsLevitzki

/-! The ambient cycle of a finite closed subscheme has the exact support
of the closed immersion, including positive local multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {Z X : Scheme.{u}}

/-- At each point of the actual finite scheme the stalk has finite positive length. -/
theorem actualFiniteSchemeFundamentalCycle_pos
    (f : Z ⟶ Spec (CommRingCat.of K)) [IsFinite f] (z : Z) :
    0 < actualFiniteSchemeFundamentalCycle f z := by
  let : IsAffine Z := isAffine_of_isAffineHom f
  let B := Γ(Z, ⊤)
  let a : CommRingCat.of K ⟶ B := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let : Algebra K B := a.hom.toAlgebra
  have hFinite : a.hom.Finite := f.finite_appTop.comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).surjective)
  let : Module.Finite K B := hFinite
  let : IsArtinianRing B := IsArtinianRing.of_finite K B
  let x : Spec B := Z.isoSpec.hom z
  let R := Z.presheaf.stalk z
  let L := Localization.AtPrime x.asIdeal
  let e : R ≅ CommRingCat.of L := (asIso (Z.isoSpec.hom.stalkMap z)).symm ≪≫ Spec.stalkIso B x
  let : IsArtinianRing L := IsArtinianRing.localization_artinian x.asIdeal.primeCompl L
  let : IsArtinianRing R := e.symm.commRingCatIsoToRingEquiv.isArtinianRing
  let : IsLocalRing R := inferInstanceAs (IsLocalRing (Z.presheaf.stalk z))
  have hPos : 0 < Module.length R R := Module.length_pos
  have hNeTop : Module.length R R ≠ ⊤ := Module.length_ne_top
  rw [actualFiniteSchemeFundamentalCycle_apply]
  exact_mod_cast ENat.toNat_pos hPos.ne' hNeTop

private theorem closedImmersion_residueDegree (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) :
    i.residueDegree z = 1 := by
  have hs : Function.Surjective (i.residueFieldMap z) := by
    intro a
    obtain ⟨b, rfl⟩ := Z.residue_surjective z a
    obtain ⟨t, ht⟩ := i.stalkMap_surjective z b
    refine ⟨X.residue (i z) t, ?_⟩
    have e := congrArg (fun h : X.presheaf.stalk (i z) ⟶ Z.residueField z => h t)
      (Scheme.residue_residueFieldMap i z)
    exact e.trans (congrArg (Z.residue z) ht)
  let F := X.residueField (i z)
  let E := Z.residueField z
  let : Algebra F E := (i.residueFieldMap z).hom.toAlgebra
  let e : F ≃ₐ[F] E := AlgEquiv.ofBijective (Algebra.ofId F E) ⟨RingHom.injective _, hs⟩
  change Module.finrank F E = 1
  rw [← e.toLinearEquiv.finrank_eq, CommSemiring.finrank_self]

/-- At the image of a cut point, the ambient cycle records its actual
scheme stalk multiplicity with residue degree one. -/
theorem actualFiniteClosedSubschemeCycle_apply_at_image
    (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (CommRingCat.of K))
    [IsFinite (i ≫ p)] (z : Z) :
    actualFiniteClosedSubschemeCycle i p (i z) = actualFiniteSchemeFundamentalCycle (i ≫ p) z := by
  have hpre : i ⁻¹' {i z} = {z} := by
    ext t
    exact i.isClosedEmbedding.injective.eq_iff
  change AlgebraicCycle.map i (fun _ => ()) (fun _ => ())
    (actualFiniteSchemeFundamentalCycle (i ≫ p)) (i z) = _
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, hpre, finsum_mem_singleton]
  simp only [AlgebraicCycle.mapCoeff, ite_true, closedImmersion_residueDegree,
    Nat.cast_one, mul_one]

/-- The ambient cycle is supported on every point of the actual closed
subscheme, and each such point has positive multiplicity. -/
theorem actualFiniteClosedSubschemeCycle_support
    (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (CommRingCat.of K))
    [IsFinite (i ≫ p)] :
    Function.support (actualFiniteClosedSubschemeCycle i p) = Set.range i := by
  ext x
  change actualFiniteClosedSubschemeCycle i p x ≠ 0 ↔ x ∈ Set.range i
  constructor
  · intro h
    by_contra hx
    apply h
    have hpre : i ⁻¹' {x} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hx ⟨z, hz⟩
    change AlgebraicCycle.map i (fun _ => ()) (fun _ => ())
      (actualFiniteSchemeFundamentalCycle (i ≫ p)) x = 0
    rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, hpre, finsum_mem_empty]
  · rintro ⟨z, rfl⟩
    rw [actualFiniteClosedSubschemeCycle_apply_at_image]
    exact (actualFiniteSchemeFundamentalCycle_pos (i ≫ p) z).ne'

end WP.AlgebraicGeometry

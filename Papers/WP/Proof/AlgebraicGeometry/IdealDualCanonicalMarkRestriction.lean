import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMark
import Papers.WP.Proof.AlgebraicGeometry.IntrinsicSymmetricProjQuotientNaturality

/-! Naturality for the literal canonical marking line on the original quotient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
  (a : R →+* S) (h : I ≤ J.comap a)
  (f : Module.Dual R I →ₛₗ[a] Module.Dual S J)
  (hf : ∀ r, f (idealDualCoefficientInclusion I r) = idealDualCoefficientInclusion J (a r))

private abbrev Q (I : Ideal R) := IdealDualCoefficientCokernel I

private def cokernelRestrictionOverOriginal : Q I →ₛₗ[a] IdealDualCoefficientCokernel J :=
  ((idealDualCoefficientInclusion I).range).mapQ (idealDualCoefficientInclusion J).range f (by
    rintro _ ⟨r, rfl⟩
    change f (idealDualCoefficientInclusion I r) ∈ (idealDualCoefficientInclusion J).range
    rw [hf]
    exact ⟨a r, rfl⟩)

/-- The actual restriction of the canonical marking line acts over the induced map
of the two actual closed marking rings. -/
def idealDualCanonicalMarkRestriction :
    Q I →ₛₗ[Ideal.quotientMap J a h] IdealDualCoefficientCokernel J where
  toFun := cokernelRestrictionOverOriginal I J a f hf
  map_add' := (cokernelRestrictionOverOriginal I J a f hf).map_add
  map_smul' r x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    change cokernelRestrictionOverOriginal I J a f hf (Ideal.Quotient.mk I r • x) =
      Ideal.quotientMap J a h (Ideal.Quotient.mk I r) • cokernelRestrictionOverOriginal I J a f hf x
    rw [Ideal.quotientMap_mk, idealDualCoefficientCokernel_quotient_smul,
      idealDualCoefficientCokernel_quotient_smul, LinearMap.map_smulₛₗ]

/-- The original ideal-dual restriction commutes with its actual quotient line. -/
theorem idealDualCanonicalMarkRestriction_quotient (x : Module.Dual R I) :
    idealDualCanonicalMarkRestriction I J a h f hf (idealDualCanonicalQuotient I x) =
      idealDualCanonicalQuotient J (f x) :=
  rfl

/-- The quotient line restriction spans the target whenever the original dual restriction does. -/
theorem idealDualCanonicalMarkRestriction_span
    (hSpan : Submodule.span S (Set.range f) = ⊤) :
    Submodule.span (S ⧸ J) (Set.range (idealDualCanonicalMarkRestriction I J a h f hf)) = ⊤ := by
  let W := Submodule.span (S ⧸ J) (Set.range (idealDualCanonicalMarkRestriction I J a h f hf))
  have hMem (x : Module.Dual S J) : idealDualCanonicalQuotient J x ∈ W := by
    have hx : x ∈ Submodule.span S (Set.range f) := by rw [hSpan]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, rfl⟩ := hy
      exact Submodule.subset_span ⟨idealDualCanonicalQuotient I r, rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add l r _ _ hl hr => rw [map_add]; exact W.add_mem hl hr
    | smul s x _ hx => rw [map_smulₛₗ]; exact W.smul_mem _ hx
  apply top_unique
  intro q _
  obtain ⟨x, rfl⟩ := idealDualCanonicalQuotient_surjective J q
  exact hMem x

include hf in
/-- The actual quotient marking agrees with the existing projectivization transition. -/
theorem idealDualCanonicalMark_naturality
    (hSpan : Submodule.span S (Set.range f) = ⊤)
    (e : Q I ≃ₗ[R ⧸ I] R ⧸ I) (e' : IdealDualCoefficientCokernel J ≃ₗ[S ⧸ J] S ⧸ J) :
    idealDualCanonicalMark J e' ≫ intrinsicSymmetricProjRestriction a f hSpan =
      Spec.map (CommRingCat.ofHom (Ideal.quotientMap J a h)) ≫ idealDualCanonicalMark I e := by
  apply intrinsicSymmetricProjQuotientSection_naturality a (Ideal.quotientMap J a h)
    (Ideal.Quotient.mk I) (Ideal.Quotient.mk J)
    (idealDualCanonicalQuotient I) (idealDualCanonicalQuotient J) f
    (idealDualCanonicalMarkRestriction I J a h f hf)
    (idealDualCanonicalQuotient_surjective I) (idealDualCanonicalQuotient_surjective J)
    hSpan (idealDualCanonicalMarkRestriction_span I J a h f hf hSpan) e e'
  · apply RingHom.ext
    intro r
    rfl
  · intro m
    exact (idealDualCanonicalMarkRestriction_quotient I J a h f hf m).symm

end WP.AlgebraicGeometry

import Papers.WP.Proof.AlgebraicGeometry.ActualCommonPowerProjChart
import Papers.WP.Proof.AlgebraicGeometry.HomogeneousAwayDirectLimit
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The ratios of any generating family of a sufficiently divisible
homogeneous component define a closed immersion of the chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem aeval_surjective_of_span {R M B ι κ : Type} [CommRing R] [CommRing B]
    [Algebra R B] [AddCommGroup M] [Module R M] (L : M →ₗ[R] B) (x : κ → M)
    (h : Function.Surjective (MvPolynomial.aeval (R := R) (L ∘ x)))
    (v : ι → M) (hv : Submodule.span R (Set.range v) = ⊤) :
    Function.Surjective (MvPolynomial.aeval (R := R) (L ∘ v)) := by
  let S := Algebra.adjoin R (Set.range (L ∘ v))
  have hm (a : M) : L a ∈ S := by
    have ha : a ∈ Submodule.span R (Set.range v) := by rw [hv]; exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Algebra.subset_adjoin (Set.mem_range_self i)
    | zero => rw [map_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact S.smul_mem ha c
  have hle : Algebra.adjoin R (Set.range (L ∘ x)) ≤ S := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact hm (x i)
  intro y
  obtain ⟨p, rfl⟩ := h y
  change MvPolynomial.aeval (L ∘ x) p ∈ (MvPolynomial.aeval (R := R) (L ∘ v)).range
  rw [MvPolynomial.aeval_range]
  apply hle
  rw [← MvPolynomial.aeval_range]
  exact ⟨p, rfl⟩

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {G : ℕ → Submodule R A} [GradedAlgebra G] {d : ℕ} {s : A}

private abbrev scalars (G : ℕ → Submodule R A) [GradedAlgebra G] (s : A) :=
  (fromZeroRingHom G (Submonoid.powers s)).comp (algebraMap R (G 0))

local instance : Algebra R (Away G s) := (scalars G s).toAlgebra

private def ratio (hs : s ∈ G d) (k : ℕ) : G (k • d) →ₗ[R] Away G s :=
  (homogeneousAwayNumeratorOfDegree G hs k).comp
    (LinearEquiv.ofEq _ _ (congrArg G (homogeneousAwayDegree_eq d k).symm)).toLinearMap

/-- For all large exponents the coordinate homomorphism is surjective
for any choice of generators of that component, including any finite basis. -/
theorem exists_actualProjChart_surjectiveCoordinates (hs : s ∈ G d)
    (ht : (scalars G s).FiniteType) :
    ∃ m : ℕ, ∀ k, m ≤ k → ∀ {ι : Type} (v : ι → G (k • d)),
      Submodule.span R (Set.range v) = ⊤ →
      Function.Surjective (MvPolynomial.aeval (R := R)
        (fun i => Away.mk G hs k (v i).val (v i).property)) := by
  obtain ⟨m, hm⟩ := exists_actualProjChart_generatingRatios hs (scalars G s) ht
  refine ⟨m, ?_⟩
  intro k hk ι v hv
  obtain ⟨κ, _, x, hx⟩ := hm k hk
  exact aeval_surjective_of_span (ratio hs k) x hx v hv

/-- The affine map given by the ratios with denominator the specified
power of the chart section. -/
def actualPowerChartCoordinates (hs : s ∈ G d) (k : ℕ) {ι : Type}
    (v : ι → G (k • d)) :
    Spec (CommRingCat.of (Away G s)) ⟶ Spec (CommRingCat.of (MvPolynomial ι R)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := R)
    (fun i => Away.mk G hs k (v i).val (v i).property)).toRingHom)

/-- On the actual affine chart the ratios cut out a closed subscheme
in the coefficient affine space associated to any spanning family. -/
theorem exists_actualProjChart_closedCoordinates (hs : s ∈ G d)
    (ht : (scalars G s).FiniteType) :
    ∃ m : ℕ, ∀ k, m ≤ k → ∀ {ι : Type} (v : ι → G (k • d)),
      Submodule.span R (Set.range v) = ⊤ →
      IsClosedImmersion (actualPowerChartCoordinates hs k v) := by
  obtain ⟨m, hm⟩ := exists_actualProjChart_surjectiveCoordinates hs ht
  exact ⟨m, fun k hk _ v hv => IsClosedImmersion.spec_of_surjective _ (hm k hk v hv)⟩

end WP.AlgebraicGeometry.MarkedCurves

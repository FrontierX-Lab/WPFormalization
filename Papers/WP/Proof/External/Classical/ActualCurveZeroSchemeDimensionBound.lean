import Papers.WP.Proof.AlgebraicGeometry.ActualCurveCartierCutFinite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Bounding a space of sections by actual finite zero schemes

Every point on a finite field scheme accounts for at least one dimension
in its coordinate algebra, even at a nonreduced or nonrational point.
On a proper curve a section of degree at most d is therefore determined
by its values at d + 1 distinct rational points. The finite zero scheme
can be furnished by regular equations on the original affine charts.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.NefFoundations

variable {K : Type} [Field K]

private theorem finite_algebra_points (R : Type) [CommRing R] [Algebra K R]
    [Module.Finite K R] {n : ℕ} (z : Fin n ↪ PrimeSpectrum R) :
    n ≤ Module.finrank K R := by
  classical
  let : IsArtinianRing R := IsArtinianRing.of_finite K R
  let : Fintype (PrimeSpectrum R) := Fintype.ofFinite _
  have hn : n ≤ Fintype.card (PrimeSpectrum R) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective z z.injective
  rw [IsArtinianRing.finrank_eq_sum_primeSpectrum R K]
  refine hn.trans ?_
  calc
    _ = ∑ _ : PrimeSpectrum R, 1 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      let B := Localization.AtPrime x.asIdeal
      let : Module.Finite K B := Module.Finite.of_surjective
        (Algebra.algHom K R B).toLinearMap
        (IsArtinianRing.localization_surjective x.asIdeal.primeCompl B)
      exact Module.finrank_pos

/-- A family of distinct underlying points is bounded by the actual finite morphism rank. -/
theorem finiteScheme_points_le_rank {Z : Scheme.{0}}
    (f : Z ⟶ Spec (CommRingCat.of K)) [IsFinite f] {n : ℕ}
    (z : Fin n ↪ Z) (y : Spec (CommRingCat.of K)) :
    n ≤ f.finrank y := by
  let : IsAffine Z := isAffine_of_isAffineHom f
  let R := Γ(Z, ⊤)
  let r : CommRingCat.of K ⟶ R := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let : Algebra K R := r.hom.toAlgebra
  have hr : r.hom.Finite := f.finite_appTop.comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).surjective)
  let : Module.Finite K R := hr
  let q := actualAffineFieldMap K R
  have hq : Z.isoSpec.inv ≫ f = q := by
    rw [← Scheme.isoSpec_inv_naturality f, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have hqrank : q.finrank y = Module.finrank K R := by
    change (Spec.map (CommRingCat.ofHom (algebraMap K R))).finrank y = _
    rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  rw [← hq, Scheme.Hom.finrank_comp_left_of_isIso] at hqrank
  rw [hqrank]
  exact finite_algebra_points R
    ⟨fun j => Z.isoSpec.hom (z j), Z.isoSpec.hom.isOpenEmbedding.injective.comp z.injective⟩

/-- Distinct points of the ambient scheme lying on the finite closed cut count
at most its intrinsic zero-cycle degree, with its genuine multiplicities. -/
theorem finiteClosedCut_points_le_degree {Z X : Scheme.{0}}
    (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (CommRingCat.of K))
    [IsProper p] [IsFinite (i ≫ p)] {n : ℕ} (x : Fin n ↪ X)
    (hx : ∀ j, x j ∈ Set.range i) :
    (n : ℤ) ≤ actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) := by
  choose z hz using hx
  have hinj : Function.Injective z := by
    intro j k h
    apply x.injective
    rw [← hz j, ← hz k, h]
  let : Flat (i ≫ p) := actualFiniteOverField_flat _
  rw [actualFiniteClosedSubschemeCycle_degree i p default]
  exact_mod_cast finiteScheme_points_le_rank (i ≫ p) ⟨z, hinj⟩ default

variable {V : Type} [AddCommGroup V] [Module K V] {d : ℕ} {X : Scheme.{0}}

/-- The section space can be the space on a surface restricted to a fixed curve.
Only the values of the restrictions and their actual zero schemes are used. -/
theorem sectionRank_le_of_finite_zero_cuts
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (x : Fin (d + 1) ↪ X)
    (ev : Fin (d + 1) → V →ₗ[K] K)
    (hzero : ∀ v : V, v ≠ 0 →
      ∃ (Z : Scheme.{0}) (i : Z ⟶ X) (hc : IsClosedImmersion i) (hf : IsFinite (i ≫ p)),
        letI : IsClosedImmersion i := hc
        letI : IsFinite (i ≫ p) := hf
        actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) ≤ (d : ℤ) ∧
        ∀ j, ev j v = 0 → x j ∈ Set.range i) :
    Module.finrank K V ≤ d + 1 := by
  let e := LinearMap.pi ev
  have hinj : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).mpr
    intro v hv
    by_contra hne
    obtain ⟨Z, i, hc, hf, hdeg, hcut⟩ := hzero v hne
    have hx : ∀ j, x j ∈ Set.range i := fun j => hcut j (congrFun hv j)
    have h := (finiteClosedCut_points_le_degree i p x hx).trans hdeg
    omega
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h

/-- On a proper curve, regular Cartier equations on an affine cover suffice:
the zero schemes used in the point-count argument are automatically finite. -/
theorem sectionRank_le_of_regular_curve_cuts {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (x : Fin (d + 1) ↪ X)
    (ev : Fin (d + 1) → V →ₗ[K] K) (U : ι → X.affineOpens)
    (hdim : ∀ a, Ring.KrullDimLE 1 Γ(X, U a)) (hU : ∀ y : X, ∃ a, y ∈ (U a).1)
    (hzero : ∀ v : V, v ≠ 0 →
      ∃ (I : X.IdealSheafData) (t : ∀ a, Γ(X, U a))
        (ht : ∀ a, IsRegular (t a)) (he : ∀ a, I.ideal (U a) = Ideal.span {t a}),
        letI := actualCurveCartierCut_finite I p U hdim t ht he hU
        actualProperCycleDegree p (actualFiniteClosedSubschemeCycle I.subschemeι p) ≤ (d : ℤ) ∧
        ∀ j, ev j v = 0 → x j ∈ Set.range I.subschemeι) :
    Module.finrank K V ≤ d + 1 := by
  refine sectionRank_le_of_finite_zero_cuts p x ev ?_
  intro v hv
  obtain ⟨I, t, ht, he, hdeg, hcut⟩ := hzero v hv
  exact ⟨I.subscheme, I.subschemeι, inferInstance,
    actualCurveCartierCut_finite I p U hdim t ht he hU, hdeg, hcut⟩

end WP.NefFoundations

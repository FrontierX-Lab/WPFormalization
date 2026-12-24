import Papers.WP.Proof.AlgebraicGeometry.ActualSeparatedOrbitQuotientOpen
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Etale

/-! Descent of finite étale charts to the full quotient of an affine scheme with a free action. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations

open AlgebraicGeometry

variable {A B G K : Type} [CommRing A] [CommRing B] [Group G] [Fintype G]
    [Field K] [IsAlgClosed K] [Algebra K B] [Algebra.FiniteType K B]
    [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B]
    [SMulCommClass G K B] [Algebra.IsInvariant A B G]

/-- A collection of invariant functions meeting every rational point upstairs generates the
unit ideal downstairs via lying over and the residue field of a closed point. -/
theorem invariant_span_top_of_rational_points
    (hInj : Function.Injective (algebraMap A B)) (s : Set A)
    (h : ∀ ev : B →ₐ[K] K, ∃ d ∈ s, ev (algebraMap A B d) ≠ 0)
    [Algebra.IsIntegral A B] : Ideal.span s = ⊤ := by
  let _ : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hInj
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (Ideal.span s) hne
  let x : PrimeSpectrum A := ⟨P, hP.isPrime⟩
  obtain ⟨y, hy⟩ := Algebra.IsIntegral.comap_surjective A B x
  obtain ⟨M, hM, hsub⟩ := Ideal.exists_le_maximal y.asIdeal y.isPrime.ne_top
  let _ : Field (B ⧸ M) := Ideal.Quotient.field M
  have _ : Module.Finite K (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ M)
  let φ : (B ⧸ M) →ₐ[K] K := IsAlgClosed.lift
  obtain ⟨d, hd, hne⟩ := h (φ.comp (Ideal.Quotient.mkₐ K M))
  have hdP : d ∈ x.asIdeal := hle (Ideal.subset_span hd)
  rw [← hy] at hdP
  have hdM : algebraMap A B d ∈ M := hsub hdP
  apply hne
  change φ (Ideal.Quotient.mk M (algebraMap A B d)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hdM, map_zero]

/-- On an affine scheme of finite type over an algebraically closed field with a finite group
acting freely on rational points, the actual invariant morphism is a finite étale surjection.
The same invariant functions exhibit the local degree everywhere. -/
theorem freeAction_invariantQuotient_finite_etale_surjective [Infinite K]
    (hInj : Function.Injective (algebraMap A B))
    (hFree : ∀ (ev : B →ₐ[K] K) (g : G), g ≠ 1 → ∃ b : B, ev (g • b) ≠ ev b) :
    let q := Spec.map (CommRingCat.ofHom (algebraMap A B))
    IsFinite q ∧ Etale q ∧ Surjective q ∧
      ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ d ∈ s, actualOrbitLocalizationHasDegree B G d := by
  let _ : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hInj
  let f := algebraMap A B
  let s : Set A := {d | (Localization.awayMap f d).Finite ∧
    (Localization.awayMap f d).Etale ∧ actualOrbitLocalizationHasDegree B G d}
  let _ : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have hs : Ideal.span s = ⊤ := by
    apply invariant_span_top_of_rational_points (K := K) hInj
    intro ev
    obtain ⟨d, hd, hfin, he, _, hb⟩ := exists_freeOrbitQuotientOpen (G := G) hInj ev (hFree ev)
    exact ⟨d, ⟨(IsFinite.SpecMap_iff _).mp hfin,
      (HasRingHomProperty.Spec_iff (P := @Etale)).mp he, hb⟩, hd⟩
  refine ⟨(IsFinite.SpecMap_iff _).mpr ?_, (HasRingHomProperty.Spec_iff (P := @Etale)).mpr ?_,
    ⟨Algebra.IsIntegral.comap_surjective A B⟩, s, hs, fun _ hd => hd.2.2⟩
  · exact RingHom.finite_ofLocalizationSpan f s hs (fun r => r.property.1)
  · exact RingHom.Etale.ofLocalizationSpan f s hs (fun r => r.property.2.1)

end WP.NefFoundations

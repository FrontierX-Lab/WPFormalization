import Papers.WP.Proof.External.Classical.ActualPrimeChartOfClosedIntersection

/-! Regularity modulo a denominator by avoiding finitely many associated primes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T : Scheme.{0}}

variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R]

/-- Avoiding the associated primes modulo the denominator allows cancellation
of that denominator modulo the section equation. The ideal need not be radical. -/
theorem cancel_denominator_of_avoids_associated {r c : R} (hr : r ≠ 0)
    (h : ∀ p ∈ associatedPrimes R (R ⧸ Ideal.span {r}), c ∉ p) :
    ∀ a : R, a * r ∈ Ideal.span {c} → a ∈ Ideal.span {c} := by
  intro a ha
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
  have hbr : b ∈ Ideal.span {r} := by
    by_contra h'
    let I := Ideal.span {r}
    have he : c ∈ ⋃ p ∈ associatedPrimes R (R ⧸ I), (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_zero_divisors]
      refine ⟨Ideal.Quotient.mk I b, mt Ideal.Quotient.eq_zero_iff_mem.mp h', ?_⟩
      change Ideal.Quotient.mk I c * Ideal.Quotient.mk I b = 0
      rw [← map_mul, ← hb, Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_left a (Ideal.subset_span (Set.mem_singleton _))
    obtain ⟨p, hp, hc⟩ := Set.mem_iUnion₂.mp he
    exact h p hp hc
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hbr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨d, mul_right_cancel₀ hr ?_⟩
  rw [hb, hd]
  ring

/-- Read an actual dual section as the principal equation on a trivializing chart. -/
theorem sectionImage_eq_ratio {L : W.Modules} (s : L ⟶ unit W)
    {U : W.Opens} (e : L.over U ≅ (unit W).over U) :
    sectionImage s U = Ideal.span {inverseChartRatio e s} := by
  let E := (actualOpenFrameSections e le_rfl).symm
  have hm (a : Γ(W, U)) : Scheme.Modules.Hom.app s U (E a) = a * inverseChartRatio e s := by
    have h : E a = a • E 1 := by rw [← E.map_smul, smul_eq_mul, mul_one]
    rw [h]
    exact (s.val.app (op U)).hom.map_smul a (E 1)
  ext x
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := E.surjective y
    exact ⟨a, (hm a).trans (mul_comm a (inverseChartRatio e s))⟩
  · rintro ⟨a, rfl⟩
    exact ⟨E a, (hm a).trans (mul_comm a (inverseChartRatio e s))⟩

end WP.NefFoundations

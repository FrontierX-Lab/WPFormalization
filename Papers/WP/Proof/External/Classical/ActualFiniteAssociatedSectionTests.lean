import Papers.WP.Proof.External.Classical.ActualCancelByAssociatedPrimes

/-! One finite set of actual scheme points enforces saturation on a given chart. -/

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

variable {L : W.Modules} (hl : HasUnitFrames L)

/-- Nonvanishing at a point tests the local equation in the corresponding prime. -/
theorem ratio_notMem_prime_of_nonzero (U : W.affineOpens)
    (e : L.over U.val ≅ (unit W).over U.val) (s : L ⟶ unit W)
    (P : PrimeSpectrum Γ(W, U.val)) (h : DualSectionNonzeroAt s (U.property.fromSpec P))
    (hf : HasUnitFrames L) : inverseChartRatio e s ∉ P.asIdeal := by
  have hx : U.property.fromSpec P ∈ U.val := by
    exact U.property.opensRange_fromSpec.le ⟨P, rfl⟩
  have hp := h.off hf
  rw [Scheme.IdealSheafData.range_subschemeι] at hp
  have hh : U.property.fromSpec P ∉
      W.zeroLocus (U := U.val) (sectionImage s U.val) :=
    fun z => hp ((Scheme.IdealSheafData.mem_support_iff_of_mem
      (I := inverseSectionIdeal s hf) (U := U) hx).mpr z)
  rw [sectionImage_eq_ratio s e, W.zeroLocus_span, W.zeroLocus_singleton] at hh
  have hm : P ∈ U.property.fromSpec ⁻¹ᵁ W.basicOpen (inverseChartRatio e s) := not_not.mp hh
  rw [U.property.fromSpec_preimage_basicOpen, PrimeSpectrum.mem_basicOpen] at hm
  exact hm

include hl in
/-- The exceptional set consists of the points of associated primes of the
denominator quotient. This includes embedded primes. -/
theorem finite_tests_for_cancellation [IsIntegral W] [IsLocallyNoetherian W]
    (B : W.affineOpens) [Nonempty B.val]
    (e : L.over B.val ≅ (unit W).over B.val) (r : Γ(W, B.val)) (hr : r ≠ 0) :
    ∃ S : Set W, S.Finite ∧ ∀ s : L ⟶ unit W, (∀ x ∈ S, DualSectionNonzeroAt s x) →
      ∀ a : Γ(W, B.val), a * r ∈ sectionImage s B.val → a ∈ sectionImage s B.val := by
  let R := Γ(W, B.val)
  let _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian B
  let Q := R ⧸ Ideal.span {r}
  let _ : Finite (associatedPrimes R Q) :=
    Set.finite_coe_iff.mpr (associatedPrimes.finite R Q)
  let j (p : associatedPrimes R Q) : W :=
    B.property.fromSpec ⟨p.val, IsAssociatedPrime.isPrime p.property⟩
  refine ⟨Set.range j, Set.finite_range j, ?_⟩
  intro s hs
  rw [sectionImage_eq_ratio s e]
  apply cancel_denominator_of_avoids_associated hr
  intro p hp
  exact ratio_notMem_prime_of_nonzero B e s ⟨p, IsAssociatedPrime.isPrime hp⟩
    (hs (j ⟨p, hp⟩) (Set.mem_range_self _)) hl

end WP.NefFoundations

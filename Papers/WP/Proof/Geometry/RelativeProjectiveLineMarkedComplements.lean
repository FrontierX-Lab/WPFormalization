import Papers.WP.Proof.Geometry.RelativeProjectiveLineCharts
import Mathlib.RingTheory.Polynomial.Ideal

/-! The standard zero-coordinate section of each actual relative chart
is precisely the complement of the other chart over every coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped WP.Geometry.RelativeP1

namespace WP.Geometry.RelativeP1

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

/-- Evaluation in one of the two actual polynomial charts. -/
def chartMark (b : Bool) (r : R) : Spec (CommRingCat.of R) ⟶ Line K R ρ :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom r)) ≫ polynomialChart K R ρ b

@[reassoc]
theorem chartMark_ground (b : Bool) (r : R) :
    chartMark K R ρ b r ≫ toBase K R ρ = 𝟙 _ := by
  rw [chartMark, Category.assoc, polynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext a
  exact Polynomial.eval_C

/-- Reciprocal-chart membership is the basic open of the coordinate in
either actual polynomial chart. -/
theorem chart_preimage_other (b : Bool) : polynomialChart K R ρ b ⁻¹ᵁ
    (polynomialChart K R ρ (!b)).opensRange = PrimeSpectrum.basicOpen (X : Polynomial R) := by
  cases b
  · exact primary_preimage_infinity K R ρ
  · change polynomialChart K R ρ true ⁻¹ᵁ
      (polynomialChart K R ρ false).opensRange = _
    have h := (overlap_isPullback K R ρ).isoPullback_inv_fst
    have hRange := congrArg (fun f : pullback (polynomialChart K R ρ true)
        (polynomialChart K R ρ false) ⟶ Spec (CommRingCat.of (Polynomial R)) =>
      Set.range f) h
    simp only [← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_comp_of_isIso] at hRange
    rw [← Scheme.Hom.opensRange_pullbackFst, ← TopologicalSpace.Opens.ext hRange,
      overlapMorphism_range]

set_option maxHeartbeats 1000000 in
-- The two-chart complement proof unfolds the actual base-changed scheme carriers.
/-- Scheme-theoretic standard sections have the correct topological
complements on the entire relative line. -/
theorem zero_chartMark_range (b : Bool) :
    Set.range (chartMark K R ρ b 0) =
      ((polynomialChart K R ρ (!b)).opensRange : Set (Line K R ρ))ᶜ := by
  have hEval : Set.range (Spec.map (CommRingCat.ofHom (evalRingHom (0 : R)))) =
      (↑(PrimeSpectrum.basicOpen (X : R[X])) : Set (PrimeSpectrum R[X]))ᶜ := by
    change Set.range (PrimeSpectrum.comap (evalRingHom (0 : R))) = _
    rw [range_comap_of_surjective R _ (Polynomial.eval_surjective 0), Polynomial.ker_evalRingHom]
    rw [map_zero, sub_zero, PrimeSpectrum.zeroLocus_span]
    ext p
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, Set.mem_compl_iff]
    change X ∈ p.asIdeal ↔ ¬ p ∈ PrimeSpectrum.basicOpen (X : R[X])
    rw [PrimeSpectrum.mem_basicOpen, not_not]
  have hPred (x : Spec (CommRingCat.of (Polynomial R))) :
      polynomialChart K R ρ b x ∈ (polynomialChart K R ρ (!b)).opensRange ↔
        x ∈ PrimeSpectrum.basicOpen (X : R[X]) := by
    change x ∈ polynomialChart K R ρ b ⁻¹ᵁ (polynomialChart K R ρ (!b)).opensRange ↔ _
    rw [chart_preimage_other]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    rw [Set.mem_compl_iff, chartMark, Scheme.Hom.comp_apply]
    let z := Spec.map (CommRingCat.ofHom (evalRingHom (0 : R))) x
    change ¬ polynomialChart K R ρ b z ∈ (polynomialChart K R ρ (!b)).opensRange
    have hx : z ∈ Set.range (Spec.map (CommRingCat.ofHom (evalRingHom (0 : R)))) := ⟨x,rfl⟩
    have hz : z ∈ (↑(PrimeSpectrum.basicOpen (X : R[X])) : Set (PrimeSpectrum R[X]))ᶜ :=
      hEval ▸ hx
    exact fun hm => hz ((hPred _).mp hm)
  · intro y hy
    obtain ⟨c,x,hx⟩ := (twoChartCover K R ρ).exists_eq y
    change polynomialChart K R ρ c x = y at hx
    have hcb : c = b := by
      by_contra hn
      have he : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      exact hy ⟨x,hx⟩
    subst c
    subst y
    have hn : x ∉ PrimeSpectrum.basicOpen (X : R[X]) := fun hm => hy ((hPred _).mpr hm)
    have hRange : x ∈ Set.range (Spec.map (CommRingCat.ofHom (evalRingHom (0 : R)))) :=
      hEval.symm ▸ hn
    obtain ⟨z,rfl⟩ := hRange
    exact ⟨z,rfl⟩

end WP.Geometry.RelativeP1

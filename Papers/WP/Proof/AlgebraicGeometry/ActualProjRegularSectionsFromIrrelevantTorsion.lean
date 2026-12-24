import Papers.WP.Proof.AlgebraicGeometry.ActualProjRegularHomogeneousAvoidance
import Papers.WP.Proof.AlgebraicGeometry.ActualProjClosedComponentAvoidance
import Mathlib.RingTheory.GradedAlgebra.Radical

/-! A basepoint-free homogeneous linear system has a regular member on a
coordinate ring without irrelevant torsion. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry TopologicalSpace Topology

namespace WP.AlgebraicGeometry

universe u v w

/-- The absence of irrelevant torsion rules out an associated prime
containing the whole linear system, even when there are embedded primes. -/
theorem exists_actualProj_regular_section_of_irrelevantTorsionFree
    {K : Type u} [Field K] [Infinite K] {A : Type v} [CommRing A] [Algebra K A]
    [IsNoetherianRing A] (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]
    {I : Type w} [Finite I] (p : I → Proj 𝒜) (d : ℕ)
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ f : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (f : A))
    (hNoTorsion : ∀ x : A,
      (∀ a ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal, a * x = 0) → x = 0) :
    ∃ f : 𝒜 d, IsRegular (f : A) ∧ ∀ i, p i ∈ Proj.basicOpen 𝒜 (f : A) := by
  apply exists_actualProj_regular_homogeneous_avoidance 𝒜 p d (fun i => hBasepointFree (p i))
  intro P hP
  obtain ⟨hPrime, x, hAnn⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hP)
  by_contra hNoSection
  push Not at hNoSection
  have hIrrelevant : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ P := by
    by_contra hRelevant
    let H := P.homogeneousCore 𝒜
    have hCore : H.toIdeal ≤ P := Ideal.toIdeal_homogeneousCore_le 𝒜 P
    have hProjective : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ H := by
      intro h
      have hIrrelevantCore : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ H.toIdeal := h
      exact hRelevant (hIrrelevantCore.trans hCore)
    let y : ProjectiveSpectrum 𝒜 := ⟨H, hPrime.homogeneousCore (𝒜 := 𝒜), hProjective⟩
    obtain ⟨f, hf⟩ := hBasepointFree y
    have hfH : (f : A) ∈ H :=
      Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, f.property⟩ (hNoSection f)
    exact ((Proj.mem_basicOpen 𝒜 (f : A) y).mp hf) hfH
  have hx : x = 0 := hNoTorsion x fun a ha => by
    have h := hIrrelevant ha
    rw [hAnn, Submodule.mem_colon_singleton, Submodule.mem_bot] at h
    simpa only [smul_eq_mul] using h
  have hOne : (1 : A) ∈ P := by
    rw [hAnn, Submodule.mem_colon_singleton, Submodule.mem_bot, hx, smul_zero]
  exact hPrime.ne_top (P.eq_top_of_isUnit_mem hOne isUnit_one)

/-- On a coordinate ring without irrelevant torsion, the cut lowering the
dimension of a prescribed closed subset is also a regular equation of the
original ring. The statement applies afresh to each saturated residual Proj. -/
theorem exists_actualProj_regularCut_decreases_closedDimension
    {K : Type u} [Field K] [Infinite K] {A : Type v} [CommRing A] [Algebra K A]
    [IsNoetherianRing A] (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]
    [NoetherianSpace (Proj 𝒜)] (d : ℕ)
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ f : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (f : A))
    (hNoTorsion : ∀ x : A,
      (∀ a ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal, a * x = 0) → x = 0)
    {C : Set (Proj 𝒜)} (hC : IsClosed C) {n : ℕ} (hDim : topologicalKrullDim C ≤ n) :
    ∃ f : 𝒜 d, IsRegular (f : A) ∧
      topologicalKrullDim {x : C | (x : Proj 𝒜) ∉ Proj.basicOpen 𝒜 (f : A)} < n := by
  let : QuasiSober C := hC.isClosedEmbedding_subtypeVal.quasiSober
  let : Finite (irreducibleComponents C) :=
    Set.finite_coe_iff.mpr NoetherianSpace.finite_irreducibleComponents
  let point (Z : irreducibleComponents C) : Proj 𝒜 := (genericPoints.ofComponent Z).1.1
  obtain ⟨f, hRegular, hAvoid⟩ :=
    exists_actualProj_regular_section_of_irrelevantTorsionFree 𝒜 point d hBasepointFree hNoTorsion
  refine ⟨f, hRegular, actualClosedSubspace_dimension_lt_of_noComponent ?_ hDim ?_⟩
  · exact (Proj.basicOpen 𝒜 (f : A)).isOpen.isClosed_compl.preimage continuous_subtype_val
  · intro Z hZ hIncl
    let component : irreducibleComponents C := ⟨Z, hZ⟩
    exact hIncl (genericPoints.isGenericPoint_ofComponent component).mem (hAvoid component)

end WP.AlgebraicGeometry

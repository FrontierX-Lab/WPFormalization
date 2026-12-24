import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Positive-degree homogeneous equations whose number is bounded by the
dimension of the original projective scheme have a common projective zero. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry TopologicalSpace

namespace WP.AlgebraicGeometry

universe u v

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]

private def degreeZeroProjection : A →+* (𝒜 0) where
  toFun a := DirectSum.decompose 𝒜 a 0
  map_one' := Subtype.ext (map_one (GradedRing.projZeroRingHom 𝒜))
  map_mul' a b := Subtype.ext (map_mul (GradedRing.projZeroRingHom 𝒜) a b)
  map_zero' := Subtype.ext (map_zero (GradedRing.projZeroRingHom 𝒜))
  map_add' a b := Subtype.ext (map_add (GradedRing.projZeroRingHom 𝒜) a b)

private theorem irrelevant_isPrime [IsDomain (𝒜 0)] :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime := by
  have he : RingHom.ker (degreeZeroProjection 𝒜) = (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    ext a
    change degreeZeroProjection 𝒜 a = 0 ↔ a ∈ HomogeneousIdeal.irrelevant 𝒜
    rw [HomogeneousIdeal.mem_irrelevant_iff]
    exact Subtype.ext_iff
  rw [← he]
  exact RingHom.ker_isPrime (degreeZeroProjection 𝒜)

private theorem homogeneous_prime_le_irrelevant
    (hUnit : ∀ x ∈ 𝒜 0, x ≠ (0 : A) → IsUnit x)
    (P : HomogeneousIdeal 𝒜) (hP : P.toIdeal.IsPrime) :
    P ≤ HomogeneousIdeal.irrelevant 𝒜 := by
  intro a ha
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  by_contra hn
  have hm : GradedRing.proj 𝒜 0 a ∈ P.toIdeal :=
    (Ideal.IsHomogeneous.mem_iff 𝒜 P.isHomogeneous).mp ha 0
  have hu := hUnit _ (SetLike.coe_mem (DirectSum.decompose 𝒜 a 0)) hn
  exact hP.ne_top (P.toIdeal.eq_top_of_isUnit_mem hm hu)

private theorem primeChainOfClosedChain (n : ℕ) (hdim : n ≤ topologicalKrullDim (Proj 𝒜)) :
    ∃ s : LTSeries (PrimeSpectrum A), s.length = n ∧
      ∃ x : ProjectiveSpectrum 𝒜, s.last.asIdeal = x.asHomogeneousIdeal.toIdeal := by
  obtain ⟨s, hs⟩ := Order.le_krullDim_iff.mp hdim
  let generic (C : (IrreducibleCloseds (Proj 𝒜))ᵒᵈ) : ProjectiveSpectrum 𝒜 :=
    (OrderDual.ofDual C).2.genericPoint
  let p (C : (IrreducibleCloseds (Proj 𝒜))ᵒᵈ) : PrimeSpectrum A :=
    ⟨(generic C).asHomogeneousIdeal.toIdeal, (generic C).isPrime⟩
  have hclosure (C : (IrreducibleCloseds (Proj 𝒜))ᵒᵈ) :
      closure ({generic C} : Set (Proj 𝒜)) = (OrderDual.ofDual C : IrreducibleCloseds (Proj 𝒜)) :=
    (OrderDual.ofDual C).2.closure_genericPoint (OrderDual.ofDual C).3
  have hmono : StrictMono p := by
    intro C D hCD
    let C₀ : IrreducibleCloseds (Proj 𝒜) := OrderDual.ofDual C
    let D₀ : IrreducibleCloseds (Proj 𝒜) := OrderDual.ofDual D
    change D₀ < C₀ at hCD
    have hDC : (D₀ : Set (Proj 𝒜)) ⊆ C₀ := hCD.le
    have hgD : generic D ∈ (D₀ : Set (Proj 𝒜)) :=
      (D₀.2.isGenericPoint_genericPoint D₀.3).mem
    apply (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
    change (generic C).asHomogeneousIdeal < (generic D).asHomogeneousIdeal
    apply (ProjectiveSpectrum.as_ideal_lt_as_ideal 𝒜 _ _).mpr
    apply lt_of_le_not_ge
    · apply (ProjectiveSpectrum.le_iff_mem_closure 𝒜 _ _).mpr
      change generic D ∈ closure ({generic C} : Set (Proj 𝒜))
      rw [hclosure C]
      exact hDC hgD
    · intro h
      have hPoint := (ProjectiveSpectrum.le_iff_mem_closure 𝒜 _ _).mp h
      have hCl : closure ({generic C} : Set (Proj 𝒜)) ⊆ closure {generic D} :=
        closure_minimal (Set.singleton_subset_iff.mpr hPoint) isClosed_closure
      rw [hclosure C, hclosure D] at hCl
      exact hCD.not_ge hCl
  let rev : LTSeries ((IrreducibleCloseds (Proj 𝒜))ᵒᵈ) := s.reverse
  let output := LTSeries.map rev p hmono
  exact ⟨output, hs, generic rev.last, rfl⟩

/-- In a graded coordinate ring with degree-zero field, the homogeneous
irrelevant ideal has height strictly greater than the projective dimension
lower bound. -/
theorem actualProj_irrelevant_height_gt [IsDomain (𝒜 0)]
    (hUnit : ∀ x ∈ 𝒜 0, x ≠ (0 : A) → IsUnit x) {n : ℕ}
    (hdim : n ≤ topologicalKrullDim (Proj 𝒜)) :
    (n : ℕ∞) < (HomogeneousIdeal.irrelevant 𝒜).toIdeal.height := by
  obtain ⟨s, hs, x, hx⟩ := primeChainOfClosedChain 𝒜 n hdim
  have hLen : (n : ℕ∞) ≤ x.asHomogeneousIdeal.toIdeal.height := by
    rw [← hx, PrimeSpectrum.height_eq_orderHeight, ← hs]
    exact Order.length_le_height_last
  let : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime :=
    irrelevant_isPrime 𝒜
  have hlt : x.asHomogeneousIdeal < HomogeneousIdeal.irrelevant 𝒜 :=
    lt_of_le_not_ge (homogeneous_prime_le_irrelevant 𝒜 hUnit _ x.isPrime) x.not_irrelevant_le
  have hStep := Ideal.height_add_one_le_of_lt_of_isPrime
    (show x.asHomogeneousIdeal.toIdeal < (HomogeneousIdeal.irrelevant 𝒜).toIdeal from hlt)
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top n)).mp
    ((add_le_add hLen (show (1 : ℕ∞) ≤ 1 from le_rfl)).trans hStep)

/-- The given list of homogeneous positive-degree equations has a common
point on the original `Proj`, when the dimension is at least its length. -/
theorem exists_actualProj_point_on_homogeneous_cut [IsNoetherianRing A] [IsDomain (𝒜 0)]
    (hUnit : ∀ x ∈ 𝒜 0, x ≠ (0 : A) → IsUnit x)
    (L : List A) (hL : ∀ f ∈ L, ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d)
    (hDim : L.length ≤ topologicalKrullDim (Proj 𝒜)) :
    ∃ x : Proj 𝒜, ∀ f ∈ L, x ∉ Proj.basicOpen 𝒜 f := by
  classical
  let S := L.toFinset
  let I : Ideal A := Ideal.span (S : Set A)
  have hIrr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime :=
    irrelevant_isPrime 𝒜
  have hI : I ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨d, hd, h⟩ := hL f (List.mem_toFinset.mp hf)
    exact HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd h
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes (ne_top_of_le_ne_top hIrr.ne_top hI)
  let Q := P.homogeneousCore 𝒜
  have hQ : Q.toIdeal.IsPrime := hP.isPrime.homogeneousCore
  have hBelow : I ≤ Q.toIdeal := by
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨d, _, hd⟩ := hL f (List.mem_toFinset.mp hf)
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, hd⟩ (hP.le (Ideal.subset_span hf))
  have hCore : Q.toIdeal ≤ P := Ideal.toIdeal_homogeneousCore_le 𝒜 P
  have hQP : Q.toIdeal = P := le_antisymm hCore (hP.2 ⟨hQ, hBelow⟩ hCore)
  have hBound : P.height ≤ (L.length : ℕ∞) :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP).trans
      (by exact_mod_cast List.toFinset_card_le (l := L))
  have hRelevant : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ Q := by
    intro h
    have hHeight := Ideal.height_mono
      (show (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Q.toIdeal from h)
    rw [hQP] at hHeight
    exact (actualProj_irrelevant_height_gt 𝒜 hUnit hDim).not_ge (hHeight.trans hBound)
  let x : ProjectiveSpectrum 𝒜 := ⟨Q, hQ, hRelevant⟩
  refine ⟨x, fun f hf hopen => ?_⟩
  exact (Proj.mem_basicOpen 𝒜 f x).mp hopen
    (hBelow (Ideal.subset_span (List.mem_toFinset.mpr hf)))

end WP.AlgebraicGeometry

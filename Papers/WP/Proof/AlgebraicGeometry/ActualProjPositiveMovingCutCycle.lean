import Papers.WP.Proof.AlgebraicGeometry.ActualProjFiniteMovingQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualPositiveFiniteClosedCutCycle
import Papers.WP.Proof.AlgebraicGeometry.ActualGradedGroundField

/-! The actual zero cycle of a maximal sequence of moving cuts has positive degree. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

universe u

private theorem cycle_support_subset_range {K : Type u} [Field K] {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ Spec (CommRingCat.of K))
    [IsFinite (i ≫ p)] : Function.support (actualFiniteClosedSubschemeCycle i p) ⊆ Set.range i := by
  change (AlgebraicCycle.map i (fun _ => ()) (fun _ => ())
    (actualFiniteSchemeFundamentalCycle (i ≫ p))).support ⊆ Set.range i
  unfold AlgebraicCycle.map
  apply Function.locallyFinsupp.support_map_subset_of_forall_mem (s := Set.univ)
  · exact Set.subset_univ _
  · intro z _ _
    exact Set.mem_range_self z

/-- The positive degree is taken on the original proper projective scheme,
using the scheme multiplicities of the homogeneous quotient. -/
theorem exists_actualProj_positive_moving_cut_cycle
    {K A : Type u} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [Nontrivial A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] [NoetherianSpace (Proj 𝒜)]
    (p : Proj 𝒜 ⟶ Spec (CommRingCat.of K)) [IsProper p] {d n : ℕ} (hd : 0 < d)
    (hConst : ∀ a ∈ 𝒜 0, ∃ k : K, algebraMap K A k = a)
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ f : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (f : A))
    {T : Set (Proj 𝒜)} (hT : IsClosed T)
    (hDim : topologicalKrullDim (Proj 𝒜) = n) (hBad : topologicalKrullDim T < n) :
    ∃ L : List A, L.length = n ∧ ∃ h : ∀ s ∈ L, s ∈ 𝒜 d,
      let I := actualHomogeneousCutIdeal 𝒜 L (fun s hs => ⟨d, h s hs⟩)
      let q := actualHomogeneousQuotientMk 𝒜 I
      let hq : Function.Surjective q := Ideal.Quotient.mk_surjective
      let i := actualProjMapOfSurjective q hq
      ∃ hFinite : IsFinite (i ≫ p),
        letI : IsClosedImmersion i := actualProjMapOfSurjective_isClosedImmersion q hq
        letI : IsFinite (i ≫ p) := hFinite
        Disjoint (Function.support (actualFiniteClosedSubschemeCycle i p)) T ∧
          0 < actualProperCycleDegree p (actualFiniteClosedSubschemeCycle i p) := by
  let : IsDomain (𝒜 0) := (actualGradedDegreeZero_equivGroundField 𝒜 hConst).toMulEquiv.isDomain K
  have hUnit : ∀ a ∈ 𝒜 0, a ≠ (0 : A) → IsUnit a :=
    fun _ ha hna => actualGradedDegreeZero_nonzero_isUnit 𝒜 hConst ha hna
  obtain ⟨L, hLength, hHom, hFinite, hAvoid, hNonempty⟩ :=
    exists_actualProj_nonempty_finite_moving_quotient 𝒜 p hd hUnit hBasepointFree hT hDim hBad
  let I := actualHomogeneousCutIdeal 𝒜 L (fun s hs => ⟨d, hHom s hs⟩)
  let q := actualHomogeneousQuotientMk 𝒜 I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let i := actualProjMapOfSurjective q hq
  let : IsClosedImmersion i := actualProjMapOfSurjective_isClosedImmersion q hq
  let : IsFinite (i ≫ p) := hFinite
  let : Nonempty (Proj (actualHomogeneousQuotientGrade 𝒜 I)) := hNonempty
  have hSupport : Disjoint (Function.support (actualFiniteClosedSubschemeCycle i p)) T :=
    hAvoid.mono_left (cycle_support_subset_range i p)
  have hPositive := actualFiniteClosedSubschemeCycle_degree_pos i p
  exact ⟨L, hLength, hHom, hFinite, hSupport, hPositive⟩

end WP.AlgebraicGeometry

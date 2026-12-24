import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedComponentNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedRestOfCurveComponent
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Connectedness and an original marking give an actual marked or
attaching point on every normalized component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 850000 in
-- A component missing both all original marks and all other components would be clopen.
/-- Every actual irreducible component of the connected original curve
with an original marked point contains a marked or attaching point. -/
theorem actualMarkedConnectedCurve_component_hasSpecialPoint
    {K : Type} [Field K] {X : Scheme.{0}} [IsNoetherian X] [PreconnectedSpace X] {n : ℕ}
    (s : Fin (n + 1) → (Spec (CommRingCat.of K) ⟶ X))
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X) :
    (Z ∩ (markedSet s ∪ otherComponentSet Z)).Nonempty := by
  by_contra h
  let W := otherComponentSet Z
  have hCov : Z ∪ W = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨Y, hY, hxY⟩ := hx
    by_cases he : Y = Z
    · exact Or.inl (he ▸ hxY)
    · exact Or.inr ⟨Y, hY, he, hxY⟩
  have hC : Z = Wᶜ := by
    ext x
    constructor
    · intro hx hw
      exact h ⟨x, hx, Or.inr hw⟩
    · intro hw
      have hx : x ∈ Z ∪ W := hCov.symm ▸ Set.mem_univ x
      exact hx.resolve_right hw
  have hZOpen : IsOpen Z := by
    rw [hC]
    exact (otherComponentsClosed Z).isClosed'.isOpen_compl
  have hWhole : Z = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_of_mem_irreducibleComponents Z hZ, hZOpen⟩ hZ.1.nonempty
  let z := s 0 (IsLocalRing.closedPoint K)
  exact h ⟨z, hWhole.symm ▸ Set.mem_univ z, Or.inl ⟨0, Set.mem_range_self _⟩⟩

set_option maxHeartbeats 1250000 in
-- Count only literal preimages of the original marked and attaching points on this component.
/-- On the genuine normalization of each original reduced nodal
component, the preimages of the original marks and of the intersections
with other components form a finite nonempty set. -/
theorem actualMarkedNodalNormalizedComponent_specialPoints_finite_nonempty
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X A : Scheme.{0}}
    [IsNoetherian X] [IsReduced X] [IsReduced A] [PreconnectedSpace X]
    {n g : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)
    (s : Fin (n + 1) → (Spec (CommRingCat.of K) ⟶ X))
    (i : A ⟶ X) [IsClosedImmersion i] (hI : Set.range i ∈ irreducibleComponents X) :
    let _ : IsIntegral A := actualReducedClosedComponent_isIntegral i hI
    let ν := actualIntegralSchemeNormalizationMap A
    let P := (ν ≫ i) ⁻¹' (markedSet s ∪ otherComponentSet (Set.range i))
    P.Finite ∧ P.Nonempty := by
  intro hA ν P
  let _ : IsIntegral A := hA
  let _ : IsProper q := F.proper
  let p := i ≫ q
  let _ : IsProper p := inferInstanceAs (IsProper (i ≫ q))
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite p
  let _ : Surjective ν := actualIntegralSchemeNormalizationMap_surjective p
  let _ : IsFinite (ν ≫ i) := inferInstance
  have hMarks : (markedSet s).Finite := by
    have hSet : markedSet s = ⋃ j, Set.range (s j) := by ext x; simp [markedSet]
    rw [hSet]
    exact Set.finite_iUnion fun _ ↦ Set.finite_range _
  have hInter : (irreducibleComponentOverlap X).Finite :=
    (actual_prestable_fibre_finite_componentOverlaps F).2.1
  refine ⟨((ν ≫ i).finite_preimage (hMarks.union hInter)).subset ?_, ?_⟩
  · intro x hx
    change (ν ≫ i) x ∈ markedSet s ∪ otherComponentSet (Set.range i) at hx
    rcases hx with hMark | ⟨Y, hY, hne, hy⟩
    · exact Or.inl hMark
    · exact Or.inr ⟨⟨Set.range i, hI⟩, ⟨Y, hY⟩,
        fun h ↦ hne (congrArg Subtype.val h).symm, Set.mem_range_self _, hy⟩
  · obtain ⟨z, ⟨y, rfl⟩, hz⟩ :=
      actualMarkedConnectedCurve_component_hasSpecialPoint s (Set.range i) hI
    obtain ⟨x, hx⟩ := ν.surjective y
    exact ⟨x, show i (ν x) ∈ _ by rw [hx]; exact hz⟩

end WP.AlgebraicGeometry.MarkedCurves

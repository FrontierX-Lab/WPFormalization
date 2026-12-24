import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOneNormalizedDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFieldMarkLiftOnComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilizerFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNumericalStabilityOfFiniteAutomorphisms

/-! Geometric detection and uniqueness of the exceptional component
for arbitrary one-mark deletion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {g m n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g (m + 1))
    (e : Fin (n + 1) ≃ IrreducibleComponent F.prestable.curve)
    (k : Fin (m + 1)) (j : Fin (n + 1))

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev s := F.prestable.marks
private abbrev z := IsLocalRing.closedPoint K
private abbrev point := s F k z
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev r := ν F e j ≫ i F e j ≫ q F

variable [IsProper (q F)]

theorem actualStableFieldMark_smoothAt : SmoothAt (q F) (point F k) := by
  have hx : point F k ∈ ⋃₀ irreducibleComponents ↥(X F) := by
    rw [sUnion_irreducibleComponents]
    exact Set.mem_univ _
  obtain ⟨D, hD, hxD⟩ := hx
  exact (actualStableFieldMark_lift_on_normalizedComponent F k ⟨D, hD⟩ hxD).2

variable [IsReduced (X F)] [IsNoetherian (X F)]

set_option maxHeartbeats 1350000 in
-- Compare lifts through different clopen summands of the actual normalization.
theorem actualStableFieldMark_unique_component {a b : Fin (n + 1)}
    (ha : point F k ∈ (e a).val) (hb : point F k ∈ (e b).val) : a = b := by
  let π := actualNormalizationComponentι (q F) e
  let f := (actualGenericStalkCoproductMap (X F)).fromNormalization
  have lift (l : Fin (n + 1)) (hl : point F k ∈ (e l).val) :
      ∃ x, f (π l x) = point F k := by
    obtain ⟨⟨u, hu⟩, _⟩ := actualStableFieldMark_lift_on_normalizedComponent F k (e l) hl
    refine ⟨u z, ?_⟩
    change (π l ≫ f) (u z) = _
    rw [show π l ≫ f = ν F e l ≫ i F e l from
      actualNormalizationComponentι_comp_normalization (q F) e l, ← Scheme.Hom.comp_apply, hu]
  obtain ⟨x, hx⟩ := lift a ha
  obtain ⟨y, hy⟩ := lift b hb
  have hs : point F k ∉ Set.range (actualNodalSingularι (q F)) := by
    rw [actualNodalSingularι_range]
    exact fun h => h (actualStableFieldMark_smoothAt F k)
  have he : π a x = π b y := actualGenericStalkNormalization_injOn_off_singular (q F)
    (show f (π a x) ∉ _ by rw [hx]; exact hs)
    (show f (π b y) ∉ _ by rw [hy]; exact hs) (hx.trans hy.symm)
  by_contra hn
  have hd := actualNormalizationComponentι_pairwise_disjoint (q F) e hn
  exact Set.disjoint_left.mp (Opens.coe_disjoint.mpr hd)
    (show π b y ∈ Set.range (π a) from ⟨x, he⟩) ⟨y, rfl⟩

/-- The normalized component is rational with exactly two distinguished points
after deletion. It originally had three, including the dropped marking. -/
def ActualForgetOneExceptional : Prop :=
  Module.finrank K (nativeStructureCohomology (r F e j) 1) = 0 ∧
  Nat.card (originalNormalizedSpecialPoints (q F) e (s F ∘ k.succAbove) j) = 2 ∧
  Nat.card (originalNormalizedSpecialPoints (q F) e (s F) j) = 3 ∧
  point F k ∈ (e j).val

variable [PreconnectedSpace (X F)]

set_option maxHeartbeats 1750000 in
-- Both directions use the numerical criterion on the very same normalized components.
/-- Forgetting one mark leaves an infinite stabilizer precisely
when there is a unique exceptional component carrying the dropped mark. -/
theorem actualForgetOne_not_finite_iff_existsUnique_exceptional
    [Finite (MarkedFamilyIso (q F) (q F) (s F) (s F))]
    (hNodal : AtWorstNodal (q F)) (hDim : topologicalKrullDim (X F) ≤ 1)
    (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology (q F) 1) = g) :
    ¬ Finite (MarkedFamilyIso (q F) (q F) (s F ∘ k.succAbove) (s F ∘ k.succAbove)) ↔
      ∃! a, ActualForgetOneExceptional F e k a := by
  classical
  have hs : ∀ a, (s F ∘ k.succAbove) a ≫ q F = 𝟙 _ := fun a => F.prestable.section_eq _
  constructor
  · intro hn
    have hex : ∃ a, ActualForgetOneExceptional F e k a := by
      by_contra h
      apply hn
      apply finite_actualNumericallyStableNodalMarkedAutomorphisms
        (q F) e (s F ∘ k.succAbove) hs hNodal hDim
      intro a
      exact (actualForgetOne_normalizedDegree_or_trivalentWithMark (q F) e a (s F) k
        F.prestable.section_eq hNodal hDim (actualStableFieldMark_smoothAt F k)
        hRange hGenus).resolve_right (fun ha => h ⟨a, ha⟩)
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, ha, fun b hb =>
      actualStableFieldMark_unique_component F e k hb.2.2.2 ha.2.2.2⟩
  · rintro ⟨a, ha, _⟩ h
    have hnum := actualNodalMarkedNumericalStability_of_finiteMarkedAutomorphisms (q F) e
      (s F ∘ k.succAbove) hs hNodal hDim hRange hGenus h a
    change 2 < 2 * Module.finrank K (nativeStructureCohomology (r F e a) 1) +
      Nat.card (originalNormalizedSpecialPoints (q F) e (s F ∘ k.succAbove) a) at hnum
    rw [ha.1, ha.2.1] at hnum
    omega

end WP.AlgebraicGeometry.MarkedCurves

import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCurveComponentOverlaps
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSchemeRationalPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedUnionPushout
import Papers.WP.Proof.Geometry.ActualConicComponentSpecialPoints
import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent

/-! The actual remaining closed part of a reduced curve is obtained from
the other irreducible components with their reduced closed scheme structure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Scheme.IdealSheafData WP.Geometry.ComponentStability WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsNoetherian X]

/-- The union of every other actual component, with its closed support. -/
def otherComponentsClosed (Z : Set X) : Closeds X :=
  ⟨otherComponentSet Z, by
    have h : otherComponentSet Z = ⋃₀ (irreducibleComponents X \ {Z}) := by
      ext x
      simp [otherComponentSet, and_assoc]
    rw [h, Set.sUnion_eq_biUnion]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      (fun W hW => isClosed_of_mem_irreducibleComponents W hW.1)⟩

/-- The actual closed subscheme formed by the remaining components. -/
abbrev otherComponentsSubscheme (Z : Set X) : Scheme.{0} :=
  (vanishingIdeal (otherComponentsClosed Z)).subscheme

/-- The actual closed immersion of the remaining components. -/
abbrev otherComponentsι (Z : Set X) : otherComponentsSubscheme Z ⟶ X :=
  (vanishingIdeal (otherComponentsClosed Z)).subschemeι

theorem range_otherComponentsι (Z : Set X) :
    Set.range (otherComponentsι Z) = otherComponentSet Z := by
  rw [otherComponentsι, range_subschemeι]
  rfl

/-- An actual closed component of a reduced Noetherian scheme and the
remaining closed part form a scheme pushout over their actual intersection. -/
theorem closedComponent_isPushout_with_otherComponents [IsReduced X] {A : Scheme.{0}}
    (Z : Set X) (i : A ⟶ X) [IsClosedImmersion i]
    (hi : Set.range i = Z) :
    IsPushout (pullback.fst i (otherComponentsι Z)) (pullback.snd i (otherComponentsι Z))
      i (otherComponentsι Z) := by
  apply reducedClosedUnion_isPushout i (otherComponentsι Z)
  rw [hi, range_otherComponentsι, Set.eq_univ_iff_forall]
  intro x
  have hx : x ∈ ⋃₀ irreducibleComponents X := by
    rw [sUnion_irreducibleComponents]
    trivial
  obtain ⟨W, hW, hxW⟩ := hx
  by_cases h : W = Z
  · exact Or.inl (h ▸ hxW)
  · exact Or.inr ⟨W, hW, h, hxW⟩

/-- On an actual prestable field fibre, the schematic intersection with
the other components has finitely many points. -/
theorem finite_closedComponent_intersection {K : Type} [Field K]
    {g : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)
    {A : Scheme.{0}} (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (i : A ⟶ X) [IsClosedImmersion i] (hi : Set.range i = Z) :
    Finite ↥(pullback i (otherComponentsι Z)) := by
  let j := otherComponentsι Z
  let k := pullback.fst i j ≫ i
  have hk (x : ↥(pullback i j)) : k x ∈ irreducibleComponentOverlap X := by
    have hxZ : k x ∈ Z := hi ▸ Set.mem_range_self (pullback.fst i j x)
    have hxOther : k x ∈ otherComponentSet Z := by
      rw [← range_otherComponentsι Z]
      exact ⟨pullback.snd i j x, (congrArg (fun f : pullback i j ⟶ X => f x)
        (pullback.condition (f := i) (g := j))).symm⟩
    obtain ⟨W, hW, hne, hxW⟩ := hxOther
    exact ⟨⟨Z, hZ⟩, ⟨W, hW⟩, fun h => hne (congrArg Subtype.val h).symm, hxZ, hxW⟩
  let f (x : ↥(pullback i j)) : irreducibleComponentOverlap X := ⟨k x, hk x⟩
  let : Finite (irreducibleComponentOverlap X) :=
    (actual_prestable_fibre_finite_componentOverlaps F).2.1.to_subtype
  have hK : IsClosedImmersion k := inferInstanceAs (IsClosedImmersion (pullback.fst i j ≫ i))
  exact Finite.of_injective f (fun _ _ h => k.isClosedEmbedding.injective (congrArg Subtype.val h))

/-- If the actual schematic intersection of a component with the other
components is reduced, its actual rational points give the required
coproduct description over the algebraically closed ground field. -/
theorem closedComponent_intersection_rationalPoints_isColimit {K : Type} [Field K] [IsAlgClosed K]
    {g : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)
    {A : Scheme.{0}} (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (i : A ⟶ X) [IsClosedImmersion i] (hi : Set.range i = Z)
    [IsReduced (pullback i (otherComponentsι Z))] :
    ∃ points : ↥(pullback i (otherComponentsι Z)) →
        (Spec (CommRingCat.of K) ⟶ pullback i (otherComponentsι Z)),
      (∀ x, points x ≫ pullback.fst i (otherComponentsι Z) ≫ i ≫ q = 𝟙 _) ∧
      Nonempty (IsColimit (Cofan.mk _ points)) := by
  let : Finite ↥(pullback i (otherComponentsι Z)) :=
    finite_closedComponent_intersection q F Z hZ i hi
  let : IsProper q := F.proper
  let f := pullback.fst i (otherComponentsι Z) ≫ i ≫ q
  let : LocallyOfFiniteType f := inferInstanceAs
    (LocallyOfFiniteType (pullback.fst i (otherComponentsι Z) ≫ i ≫ q))
  exact ⟨finiteReducedScheme_rationalPoint f, finiteReducedScheme_rationalPoint_ground f,
    finiteReducedScheme_rationalPoints_isColimit f⟩

end WP.AlgebraicGeometry.MarkedCurves

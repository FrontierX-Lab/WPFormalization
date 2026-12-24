import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroComponentBound
import Papers.WP.Proof.AlgebraicGeometry.GlobalFourMarkedStableFamily

/-! The boundary of a stable four-pointed rational curve consists of two lines. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
namespace WP.AlgebraicGeometry.MarkedCurves.RationalTree

variable {X : Scheme.{0}} {K : Type} [Field K]
    {q : X ⟶ Spec (CommRingCat.of K)} {s : Fin 4 → (Spec (CommRingCat.of K) ⟶ X)}

/-- Both original components, meeting in exactly one original point. -/
structure Pair (X : Scheme.{0}) where
  left : IrreducibleComponent X
  right : IrreducibleComponent X
  ne : left ≠ right
  components : ∀ Z : IrreducibleComponent X, Z = left ∨ Z = right
  node : X
  nodeLeft : node ∈ left.val
  nodeRight : node ∈ right.val
  only : ∀ x ∈ irreducibleComponentOverlap X, x = node

theorem Pair.other (P : Pair X) : otherComponentSet P.left.val = P.right.val := by
  ext x
  constructor
  · rintro ⟨Z, hZ, hne, hx⟩
    have h := (P.components ⟨Z, hZ⟩).resolve_left (fun h => hne (congrArg Subtype.val h))
    exact (congrArg Subtype.val h : Z = P.right.val) ▸ hx
  exact fun h => ⟨P.right.val, P.right.property, fun he => P.ne (Subtype.ext he.symm), h⟩

def Pair.swap (P : Pair X) : Pair X :=
  ⟨P.right, P.left, P.ne.symm, fun Z => (P.components Z).symm, P.node,
    P.nodeRight, P.nodeLeft, P.only⟩

private theorem card_two [IsReduced X] [Nonempty ↥X] [Finite (IrreducibleComponent X)]
    (h : PrestableFieldFibre q 0) (hs : RationalComponentStable q s)
    (hr : ¬ IrreducibleSpace ↥X) : Nat.card (IrreducibleComponent X) = 2 := by
  obtain ⟨hc, _⟩ := component_bound h hs
  let x := Classical.choice (inferInstance : Nonempty ↥X)
  have hx : x ∈ ⋃₀ irreducibleComponents ↥X := by
    rw [sUnion_irreducibleComponents]
    exact Set.mem_univ _
  obtain ⟨Z, hZ, _⟩ := hx
  let : Nonempty (IrreducibleComponent X) := ⟨⟨Z, hZ⟩⟩
  have hp : 0 < Nat.card (IrreducibleComponent X) := Nat.card_pos
  by_contra hne
  have ho : (irreducibleComponents ↥X).ncard = 1 := by
    change Nat.card (IrreducibleComponent X) = 1
    omega
  obtain ⟨Z, hZ⟩ := Set.ncard_eq_one.mp ho
  have hUniv : Z = Set.univ := by
    have hU := sUnion_irreducibleComponents (X := ↥X)
    rwa [hZ, Set.sUnion_singleton] at hU
  have hMem : Z ∈ irreducibleComponents ↥X := by rw [hZ]; exact Set.mem_singleton _
  apply hr
  apply (irreducibleSpace_def ↥X).mpr
  change IsIrreducible (Set.univ : Set ↥X)
  simpa only [hUniv] using hMem.1

private theorem card_overlap [IsReduced X] [Nonempty ↥X] [Finite (IrreducibleComponent X)]
    [Finite ↥(irreducibleComponentOverlap X)] (h : PrestableFieldFibre q 0)
    (hs : RationalComponentStable q s) (hc : Nat.card (IrreducibleComponent X) = 2) :
    (irreducibleComponentOverlap X).ncard = 1 := by
  have he := (component_bound h hs).2
  have hi := incidence_bound q s hs
  rw [hc] at he hi
  let f : Sigma (actualOverlapExtraBranches X) → ↥(irreducibleComponentOverlap X) := Sigma.fst
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨A, B, hAB, hA, hB⟩ := x.property
    by_cases h : (⟨A, hA⟩ : actualOverlapBranches X x) = actualOverlapAnchor X x
    · exact ⟨⟨x, ⟨⟨B, hB⟩, fun e => hAB (congrArg Subtype.val (h.trans e.symm))⟩⟩, rfl⟩
    exact ⟨⟨x, ⟨⟨A, hA⟩, h⟩⟩, rfl⟩
  have hl := Nat.card_le_card_of_surjective f hf
  obtain ⟨⟨x, _⟩, _⟩ := Nat.card_pos_iff.mp
    (show 0 < Nat.card (Sigma (actualOverlapBranches X)) by omega)
  have hp := Nat.card_pos_iff.mpr
    (show Nonempty ↥(irreducibleComponentOverlap X) ∧ Finite ↥(irreducibleComponentOverlap X)
      from ⟨⟨x⟩, inferInstance⟩)
  change Nat.card ↥(irreducibleComponentOverlap X) = 1
  omega

/-- On the actual reducible four-pointed fibre the tree has exactly two components
and precisely one common point. -/
theorem exists_pair [IsReduced X] [Nonempty ↥X]
    (h : PrestableFieldFibre q 0) (hs : RationalComponentStable q s)
    (hr : ¬ IrreducibleSpace ↥X) : Nonempty (Pair X) := by
  obtain ⟨hC, hN, _⟩ := actual_prestable_fibre_finite_componentOverlaps h
  let : Finite (IrreducibleComponent X) := hC
  let : Finite ↥(irreducibleComponentOverlap X) := hN.to_subtype
  have hc := card_two h hs hr
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (card_overlap h hs hc)
  have hx' : x ∈ irreducibleComponentOverlap X := hx.symm ▸ Set.mem_singleton _
  obtain ⟨A, B, hAB, hA, hB⟩ := hx'
  refine ⟨⟨A, B, hAB, ?_, x, hA, hB, fun y hy => Set.mem_singleton_iff.mp (hx ▸ hy)⟩⟩
  intro Z
  have hU : (Set.univ : Set (IrreducibleComponent X)).ncard = 2 := by
    rw [Set.ncard_univ]
    exact hc
  have he := Set.eq_of_subset_of_ncard_le (Set.subset_univ ({A, B} :
    Set (IrreducibleComponent X))) (by rw [hU, Set.ncard_pair hAB])
  exact Set.mem_insert_iff.mp (show Z ∈ ({A, B} : Set (IrreducibleComponent X)) by
    rw [he]; trivial)

end WP.AlgebraicGeometry.MarkedCurves.RationalTree

import Papers.WP.Proof.AlgebraicGeometry.ActualCompleteLineNotAffine

/-! Component stability of the five-marked two-conic product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.ComponentStability
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ProjectiveLineRigidity
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ConicContraction

variable {X Y U V D : Scheme.{0}} {K : Type} [Field K]

local notation "C" => IrreducibleComponent X

/-- Every nonempty irreducible open meets exactly one irreducible component. -/
theorem unique_component (O : Set X) (ho : IsOpen O) (hr : IsIrreducible O) :
    ∃ A : C, O ⊆ A.val ∧ ∀ Z : C, (Z.val ∩ O).Nonempty → Z = A := by
  obtain ⟨W, hw, he⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible O hr
  refine ⟨⟨W, hw⟩, he, ?_⟩
  intro Z hz
  have hs : Z.val ⊆ W := by
    intro x hx
    by_contra hh
    obtain ⟨y, _, hy, hy'⟩ := Z.property.1.2 O Wᶜ ho
      (isClosed_of_mem_irreducibleComponents _ hw).isOpen_compl hz ⟨x, hx, hh⟩
    exact hy' (he hy)
  exact Subtype.ext (Set.Subset.antisymm hs (Z.property.2 hw.1 hs))

theorem endpoint_meets [Finite (C)] [ConnectedSpace ↥X] (A B M : C)
    (hc : ∀ Z : C, Z = A ∨ Z = B ∨ Z = M)
    (hd : A ≠ M → B ≠ M → Disjoint A.val B.val) (ha : A ≠ M) :
    ∃ z : X, z ∈ A.val ∧ z ∈ M.val := by
  obtain ⟨U', V', hu, hv, z, hz, ht⟩ :=
    RationalTree.crossing (fun W => W = A) ⟨A, rfl⟩ ⟨M, ha.symm⟩
  subst U'
  refine ⟨z, hz, ?_⟩
  rcases (hc V').resolve_left hv with h | h
  · subst V'
    by_cases hh : B = M
    · rwa [← hh]
    exact (Set.disjoint_left.mp (hd ha hh) hz ht).elim
  rwa [← h]

variable (s : Fin 5 → (Spec (CommRingCat.of K) ⟶ X))

def Specials (A : C) : Set X := A.val ∩ (markedSet s ∪ otherComponentSet A.val)

def Triple (A : C) : Prop := ∃ x ∈ Specials s A, ∃ y ∈ Specials s A, ∃ z ∈ Specials s A,
    x ≠ y ∧ x ≠ z ∧ y ≠ z

theorem triple_card (A : C) (h : Triple s A) (j : projectiveLine K ⟶ X)
    (hj : Set.range j = A.val) : 3 ≤ (componentSpecialSet s A.val j).encard := by
  obtain ⟨x, ⟨hx, hx'⟩, y, ⟨hy, hy'⟩, z, ⟨hz, hz'⟩, hxy, hxz, hyz⟩ := h
  rw [← hj] at hx hy hz
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨w, rfl⟩ := hz
  have hu : u ∉ ({v, w} : Set ↥(projectiveLine K)) := by
    rintro (e | e)
    · exact hxy (congrArg j e)
    exact hxz (congrArg j (Set.mem_singleton_iff.mp e))
  have hv : v ≠ w := fun e => hyz (congrArg j e)
  have hle : ({u, v, w} : Set ↥(projectiveLine K)) ⊆ componentSpecialSet s A.val j :=
    Set.insert_subset hx' (Set.insert_subset hy' (Set.singleton_subset_iff.mpr hz'))
  refine le_trans ?_ (Set.encard_le_encard hle)
  rw [Set.encard_insert_of_notMem hu, Set.encard_pair hv]
  exact le_rfl

end WP.AlgebraicGeometry.MarkedCurves.ConicContraction

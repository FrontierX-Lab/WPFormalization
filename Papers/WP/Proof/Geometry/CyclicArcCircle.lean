import Papers.WP.Proof.Topology.FiniteCyclicInterval
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
open Set Metric unitInterval
open WP.External.FiniteCyclicIntervalGeometry

namespace WP.Topology.CyclicArcCircle

/-- A true complete finite cycle has a genuine bijective power enumeration, not an
arbitrary ordering which silently assumes the successor relation. -/
theorem cyclePowers_bijective {α : Type*} [Fintype α] (τ : Equiv.Perm α)
    (hτ : τ.IsCycleOn univ) (x : α) :
    Function.Bijective (fun k : Fin (Fintype.card α) => (τ ^ k.val) x) := by
  classical
  have hc : τ.IsCycleOn (Finset.univ : Finset α) := by simpa using hτ
  constructor
  · intro i j he
    have hm := (hc.pow_apply_eq_pow_apply (Finset.mem_univ x)).mp he
    apply Fin.ext
    simpa only [Finset.card_univ, Nat.ModEq, Nat.mod_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt j.isLt] using hm
  · intro y
    obtain ⟨k, hk, he⟩ := hc.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
    exact ⟨⟨k, by simpa using hk⟩, he⟩

def cycleEnumeration {α : Type*} [Fintype α] (τ : Equiv.Perm α)
    (hτ : τ.IsCycleOn univ) (x : α) : Fin (Fintype.card α) ≃ α :=
  Equiv.ofBijective _ (cyclePowers_bijective τ hτ x)

@[simp] theorem cycleEnumeration_apply {α : Type*} [Fintype α] (τ : Equiv.Perm α)
    (hτ : τ.IsCycleOn univ) (x : α) (k : Fin (Fintype.card α)) :
    cycleEnumeration τ hτ x k = (τ ^ k.val) x := rfl

theorem cycle_card_pos {α : Type*} [Fintype α] (x : α) : 0 < Fintype.card α :=
  Fintype.card_pos_iff.mpr ⟨x⟩

/-- True power enumeration transports the actual arithmetic cyclic successor,
including the final-to-first endpoint. -/
theorem cycleEnumeration_next {α : Type*} [Fintype α] (τ : Equiv.Perm α)
    (hτ : τ.IsCycleOn univ) (x : α) (k : Fin (Fintype.card α)) :
    cycleEnumeration τ hτ x (next (Fintype.card α) (cycle_card_pos x) k) =
      τ (cycleEnumeration τ hτ x k) := by
  classical
  have hc : τ.IsCycleOn (Finset.univ : Finset α) := by simpa using hτ
  change (τ ^ ((k.val + 1) % Fintype.card α)) x = τ ((τ ^ k.val) x)
  have hp : τ ((τ ^ k.val) x) = (τ ^ (k.val + 1)) x := by
    rw [pow_succ', Equiv.Perm.mul_apply]
  by_cases hk : k.val + 1 < Fintype.card α
  · rw [Nat.mod_eq_of_lt hk, hp]
  · have he : k.val + 1 = Fintype.card α := by omega
    rw [hp, he, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]
    simpa only [Finset.card_univ] using (hc.pow_card_apply (Finset.mem_univ x)).symm

/-- The complete finite-cycle endpoint fibers, with both endpoint directions explicit. -/
def CyclicFiber {α : Type*} (τ : Equiv.Perm α) (a b : α × I) : Prop :=
  a = b ∨ (a.2 = 1 ∧ b.2 = 0 ∧ τ a.1 = b.1) ∨
    (a.2 = 0 ∧ b.2 = 1 ∧ τ b.1 = a.1)

theorem CyclicFiber.symm {α : Type*} (τ : Equiv.Perm α) {a b : α × I}
    (h : CyclicFiber τ a b) : CyclicFiber τ b a := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)
  · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)

section Gluing
variable {α X : Type*} [Fintype α] [TopologicalSpace X] [T2Space X]
variable (τ : Equiv.Perm α) (hτ : τ.IsCycleOn univ) (x : α) (f : α → I → X)
variable (hf : ∀ a, Continuous (f a)) (hjoin : ∀ a, f a 1 = f (τ a) 0)
variable (hfib : ∀ a b : α × I, f a.1 a.2 = f b.1 b.2 → CyclicFiber τ a b)

/-- The actual image of the supplied real arcs. -/
def arcUnion : Set X := ⋃ a, range (f a)

omit [TopologicalSpace X] [T2Space X] in
include hjoin in
private theorem indexed_respects (a b : Fin (Fintype.card α) × I)
    (hab : endpointRelation (Fintype.card α) (cycle_card_pos x) a b) :
    f (cycleEnumeration τ hτ x a.1) a.2 = f (cycleEnumeration τ hτ x b.1) b.2 := by
  obtain ⟨ha, rfl⟩ := hab
  rw [ha, cycleEnumeration_next]
  exact hjoin _

/-- The map descends the PROVED ordinary finite cyclic endpoint quotient. -/
def polygonArcMap : Polygon (Fintype.card α) (cycle_card_pos x) → X :=
  Quot.lift (fun a => f (cycleEnumeration τ hτ x a.1) a.2)
    (indexed_respects τ hτ x f hjoin)

omit [TopologicalSpace X] [T2Space X] in
@[simp] theorem polygonArcMap_mk (a : Fin (Fintype.card α) × I) :
    polygonArcMap τ hτ x f hjoin (Quot.mk _ a) = f (cycleEnumeration τ hτ x a.1) a.2 := rfl

omit [T2Space X] in
include hf in
theorem continuous_polygonArcMap : Continuous (polygonArcMap τ hτ x f hjoin) := by
  apply continuous_quot_lift
  exact continuous_prod_of_discrete_left.mpr fun j => hf (cycleEnumeration τ hτ x j)

def polygonArcRangeMap (q : Polygon (Fintype.card α) (cycle_card_pos x)) : arcUnion f :=
  ⟨polygonArcMap τ hτ x f hjoin q, by
    induction q using Quot.ind with
    | _ a => exact mem_iUnion.mpr ⟨cycleEnumeration τ hτ x a.1, a.2, rfl⟩⟩

omit [T2Space X] in
include hf in
theorem continuous_polygonArcRangeMap : Continuous (polygonArcRangeMap τ hτ x f hjoin) :=
  (continuous_polygonArcMap τ hτ x f hf hjoin).subtype_mk _

omit [TopologicalSpace X] [T2Space X] in
include hfib in
theorem injective_polygonArcRangeMap : Function.Injective (polygonArcRangeMap τ hτ x f hjoin) := by
  intro q r he
  have he' := congrArg Subtype.val he
  induction q using Quot.ind with
  | _ a =>
    induction r using Quot.ind with
    | _ b =>
      have hval : f (cycleEnumeration τ hτ x a.1) a.2 =
          f (cycleEnumeration τ hτ x b.1) b.2 := he'
      rcases hfib (cycleEnumeration τ hτ x a.1, a.2)
        (cycleEnumeration τ hτ x b.1, b.2) hval with h | h | h
      · have hidx : a.1 = b.1 := (cycleEnumeration τ hτ x).injective (congrArg Prod.fst h)
        have ht : a.2 = b.2 := congrArg (fun c : α × I => c.2) h
        exact congrArg (Quot.mk _) (Prod.ext hidx ht)
      · apply Quot.sound
        refine ⟨h.1, ?_⟩
        apply Prod.ext
        · apply (cycleEnumeration τ hτ x).injective
          rw [cycleEnumeration_next]
          exact h.2.2.symm
        · exact h.2.1
      · symm
        apply Quot.sound
        refine ⟨h.2.1, ?_⟩
        apply Prod.ext
        · apply (cycleEnumeration τ hτ x).injective
          rw [cycleEnumeration_next]
          exact h.2.2.symm
        · exact h.1

omit [TopologicalSpace X] [T2Space X] in
theorem surjective_polygonArcRangeMap :
    Function.Surjective (polygonArcRangeMap τ hτ x f hjoin) := by
  rintro ⟨y, hy⟩
  obtain ⟨a, u, rfl⟩ := mem_iUnion.mp hy
  refine ⟨Quot.mk _ ((cycleEnumeration τ hτ x).symm a, u), ?_⟩
  apply Subtype.ext
  simp only [polygonArcRangeMap, polygonArcMap_mk, Equiv.apply_symm_apply]

/-- A genuine homeomorphism to the ACTUAL union of the supplied arcs. Ordinary
continuity and exact endpoint fibers are proved by the geometric caller. -/
def circleArcHomeomorph : AddCircle (1 : ℝ) ≃ₜ arcUnion f :=
  (WP.Topology.FiniteCyclicInterval.circleHomeomorph (Fintype.card α) (cycle_card_pos x)).trans
    ((Equiv.ofBijective (polygonArcRangeMap τ hτ x f hjoin)
      ⟨injective_polygonArcRangeMap τ hτ x f hjoin hfib,
        surjective_polygonArcRangeMap τ hτ x f hjoin⟩).toHomeomorphOfContinuousClosed
      (continuous_polygonArcRangeMap τ hτ x f hf hjoin)
      (continuous_polygonArcRangeMap τ hτ x f hf hjoin).isClosedMap)

end Gluing
end WP.Topology.CyclicArcCircle

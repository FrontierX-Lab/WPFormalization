import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCFiniteAngleCells
import Mathlib.Probability.Distributions.Uniform

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

universe u

/-- An actual ancestral context retains the child types and every full sibling tree. -/
inductive PrefixContext (α : Type u) where
  | hole
  | left (angle : α) (sibling : BinaryTree α) (rest : PrefixContext α)
  | right (angle : α) (sibling : BinaryTree α) (rest : PrefixContext α)

namespace PrefixContext

variable {α : Type u}

def depth : PrefixContext α → ℕ
  | .hole => 0
  | .left _ _ c | .right _ _ c => c.depth + 1

def sideLeaves : PrefixContext α → ℕ
  | .hole => 0
  | .left _ s c | .right _ s c => s.numLeaves + c.sideLeaves

def offset : PrefixContext α → ℕ
  | .hole => 0
  | .left _ _ c => c.offset
  | .right _ s c => s.numLeaves + c.offset

def plug : PrefixContext α → BinaryTree α → BinaryTree α
  | .hole, t => t
  | .left a s c, t => .node a (c.plug t) s
  | .right a s c, t => .node a s (c.plug t)

theorem plug_numLeaves (c : PrefixContext α) (t : BinaryTree α) :
    (c.plug t).numLeaves = c.sideLeaves + t.numLeaves := by
  induction c with
  | hole => simp only [plug, sideLeaves, Nat.zero_add]
  | left a s c hc => simp only [plug, sideLeaves, BinaryTree.numLeaves, hc]; omega
  | right a s c hc => simp only [plug, sideLeaves, BinaryTree.numLeaves, hc]; omega

theorem offset_le_sideLeaves (c : PrefixContext α) : c.offset ≤ c.sideLeaves := by
  induction c with
  | hole => exact le_rfl
  | left a s c hc => simp only [offset, sideLeaves]; omega
  | right a s c hc => simp only [offset, sideLeaves]; omega

/-- The actual left-to-right leaf indices under the terminal stub. -/
def embedTip (c : PrefixContext α) (t : BinaryTree α) :
    Fin t.numLeaves ↪ Fin (c.plug t).numLeaves where
  toFun i := ⟨c.offset + i.val, by
    rw [plug_numLeaves]
    have := c.offset_le_sideLeaves
    have := i.isLt
    omega⟩
  inj' i j hij := Fin.ext (by
    have := congrArg Fin.val hij
    dsimp at this
    omega)

@[simp]
theorem embedTip_val (c : PrefixContext α) (t : BinaryTree α) (i : Fin t.numLeaves) :
    (c.embedTip t i).val = c.offset + i.val := rfl

end PrefixContext

abbrev MarkedTree (α : Type u) := Σ t : BinaryTree α, Fin t.numLeaves

/-- The actual h-branching prefix of a uniformly marked finite tree.
`none` is precisely reaching the marked tip too soon. -/
def markedPrefix {α : Type u} : ℕ → (t : BinaryTree α) → Fin t.numLeaves →
    Option (PrefixContext α × MarkedTree α)
  | 0, t, i => some (.hole, ⟨t, i⟩)
  | _ + 1, .nil, _ => none
  | h + 1, .node a l r, i =>
    if hi : i.val < l.numLeaves then
      (markedPrefix h l ⟨i.val, hi⟩).map fun q ↦ (.left a r q.1, q.2)
    else
      (markedPrefix h r ⟨i.val - l.numLeaves, by
        have := i.isLt
        simp only [BinaryTree.numLeaves] at this
        omega⟩).map fun q ↦ (.right a l q.1, q.2)

/-- The context is the actual h-prefix of every mark below its stub, including all angles. -/
theorem markedPrefix_embed {α : Type u} (c : PrefixContext α) (t : BinaryTree α)
    (i : Fin t.numLeaves) :
    markedPrefix c.depth (c.plug t) (c.embedTip t i) = some (c, ⟨t, i⟩) := by
  induction c with
  | hole =>
    have heq : (PrefixContext.hole.embedTip t i) = i := by
      apply Fin.ext
      simp only [PrefixContext.embedTip_val, PrefixContext.offset, Nat.zero_add]
    change some ((PrefixContext.hole, ⟨t, PrefixContext.hole.embedTip t i⟩) :
      PrefixContext α × MarkedTree α) = _
    rw [heq]
  | left a s c hc =>
    have hi : c.offset + i.val < (c.plug t).numLeaves :=
      (c.embedTip t i).isLt
    change markedPrefix (c.depth + 1) (.node a (c.plug t) s)
      ⟨c.offset + i.val, _⟩ = some (.left a s c, ⟨t, i⟩)
    simp only [markedPrefix]
    rw [dite_eq_left hi]
    have heq : (⟨c.offset + i.val, hi⟩ :
        Fin (c.plug t).numLeaves) = c.embedTip t i := Fin.ext rfl
    rw [heq, hc]
    rfl
  | right a s c hc =>
    have hi : ¬ s.numLeaves + c.offset + i.val < s.numLeaves := by
      omega
    change markedPrefix (c.depth + 1) (.node a s (c.plug t))
      ⟨s.numLeaves + c.offset + i.val, _⟩ = some (.right a s c, ⟨t, i⟩)
    simp only [markedPrefix]
    rw [dite_eq_right hi]
    have heq : (⟨(s.numLeaves + c.offset + i.val) - s.numLeaves, by
        have := (c.embedTip t i).isLt
        rw [PrefixContext.embedTip_val] at this
        omega⟩ : Fin (c.plug t).numLeaves) = c.embedTip t i := by
      apply Fin.ext
      simp only [PrefixContext.embedTip_val]
      omega
    rw [heq, hc]
    rfl

/-- No other marks produce this prefix: the algorithm reconstructs both the whole
tree and the exact residual tip index. -/
theorem markedPrefix_spec {α : Type u} (h : ℕ) (t : BinaryTree α) (i : Fin t.numLeaves)
    (c : PrefixContext α) (q : MarkedTree α)
    (heq : markedPrefix h t i = some (c, q)) :
    h = c.depth ∧ t = c.plug q.1 ∧ i.val = c.offset + q.2.val := by
  induction h generalizing t c q with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
    simp only [PrefixContext.depth, PrefixContext.plug, PrefixContext.offset, Nat.zero_add,
      and_self]
  | succ h ih =>
    cases t with
    | nil => cases heq
    | node a l r =>
      simp only [markedPrefix] at heq
      split_ifs at heq with hi
      · obtain ⟨⟨d, p⟩, hp, hdp⟩ := Option.map_eq_some_iff.mp heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdp
        obtain ⟨hd, ht, hv⟩ := ih l ⟨i.val, hi⟩ d p hp
        refine ⟨by simpa only [PrefixContext.depth] using congrArg Nat.succ hd, ?_, ?_⟩
        · exact congrArg (fun u ↦ BinaryTree.node a u r) ht
        · exact hv
      · obtain ⟨⟨d, p⟩, hp, hdp⟩ := Option.map_eq_some_iff.mp heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdp
        obtain ⟨hd, ht, hv⟩ := ih r ⟨i.val - l.numLeaves, by
          have := i.isLt
          simp only [BinaryTree.numLeaves] at this
          omega⟩ d p hp
        refine ⟨by simpa only [PrefixContext.depth] using congrArg Nat.succ hd, ?_, ?_⟩
        · exact congrArg (fun u ↦ BinaryTree.node a l u) ht
        · change i.val = l.numLeaves + d.offset + p.2.val
          dsimp only at hv
          omega

/-- The off-cemetery event for a fixed actual context, forgetting the remaining mark. -/
theorem markedPrefix_context_iff {α : Type u} (c : PrefixContext α) (t : BinaryTree α)
    (i : Fin (c.plug t).numLeaves) :
    (∃ j : Fin t.numLeaves, markedPrefix c.depth (c.plug t) i = some (c, ⟨t, j⟩)) ↔
      i ∈ Set.range (c.embedTip t) := by
  constructor
  · rintro ⟨j, hj⟩
    have hv := (markedPrefix_spec c.depth (c.plug t) i c ⟨t, j⟩ hj).2.2
    exact ⟨j, Fin.ext hv.symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, markedPrefix_embed c t j⟩

/-- A finite tree has a genuinely nonempty set of possible uniform tip marks. -/
instance tipsNonempty {α : Type u} (t : BinaryTree α) : Nonempty (Fin t.numLeaves) :=
  ⟨⟨0, t.numLeaves_pos⟩⟩

def uniformTip {α : Type u} (t : BinaryTree α) : PMF (Fin t.numLeaves) :=
  PMF.uniformOfFintype _

/-- The exact uniform-mark probability of continuing below the specified stub. -/
theorem uniformTip_below_context {α : Type u} (c : PrefixContext α) (t : BinaryTree α) :
    (uniformTip (c.plug t)).toMeasure (Set.range (c.embedTip t)) =
      (t.numLeaves : ℝ≥0∞) / (c.plug t).numLeaves := by
  classical
  have hcard : Fintype.card (Set.range (c.embedTip t)) = t.numLeaves := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr (Equiv.ofInjective (c.embedTip t) (c.embedTip t).injective)).symm
  rw [uniformTip, PMF.toMeasure_uniformOfFintype_apply _ (Set.to_countable _).measurableSet,
    hcard, Fintype.card_fin]

/-- The numerator is `N-M`, not one. Counts are the actual BC nonroot leaf counts. -/
theorem uniformTip_mark_factor {α : Type u} (c : PrefixContext α) (t : BinaryTree α) :
    (uniformTip (c.plug t)).toMeasure (Set.range (c.embedTip t)) =
      (((c.plug t).numLeaves - c.sideLeaves : ℕ) : ℝ≥0∞) /
        (c.plug t).numLeaves := by
  rw [uniformTip_below_context, PrefixContext.plug_numLeaves, Nat.add_sub_cancel_left]

/-- The literal event of the implemented h-prefix has the required mark factor. -/
theorem uniformTip_prefix_probability {α : Type u} (c : PrefixContext α)
    (t : BinaryTree α) :
    (uniformTip (c.plug t)).toMeasure
      {i | ∃ j : Fin t.numLeaves,
        markedPrefix c.depth (c.plug t) i = some (c, ⟨t, j⟩)} =
      (((c.plug t).numLeaves - c.sideLeaves : ℕ) : ℝ≥0∞) /
        (c.plug t).numLeaves := by
  have heq : {i | ∃ j : Fin t.numLeaves,
      markedPrefix c.depth (c.plug t) i = some (c, ⟨t, j⟩)} =
      Set.range (c.embedTip t) := by
    ext i
    exact markedPrefix_context_iff c t i
  rw [heq, uniformTip_mark_factor]

end WP.V5.BC

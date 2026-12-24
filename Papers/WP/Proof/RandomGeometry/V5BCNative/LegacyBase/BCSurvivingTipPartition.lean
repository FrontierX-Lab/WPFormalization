import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCSpinePrefixDensity
import Mathlib.Data.Fintype.Sigma

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

def contextCode : PrefixContext Unit → ℕ
  | .hole => 0
  | .left () s c => 2 * Nat.pair (shapeCode s) (contextCode c) + 1
  | .right () s c => 2 * Nat.pair (shapeCode s) (contextCode c) + 2

theorem contextCode_injective : Function.Injective contextCode := by
  intro c
  induction c with
  | hole =>
    intro d hd
    cases d with
    | hole => rfl
    | left a s c => cases a; simp only [contextCode] at hd; omega
    | right a s c => cases a; simp only [contextCode] at hd; omega
  | left a s c ih =>
    cases a
    intro d hd
    cases d with
    | hole => simp only [contextCode] at hd; omega
    | left a t d =>
      cases a
      have hp : Nat.pair (shapeCode s) (contextCode c) =
          Nat.pair (shapeCode t) (contextCode d) := by
        simp only [contextCode] at hd
        omega
      obtain ⟨hs, hc⟩ := Nat.pair_eq_pair.mp hp
      exact congrArg₂ (PrefixContext.left ()) (shapeCode_injective hs) (ih hc)
    | right a t d => cases a; simp only [contextCode] at hd; omega
  | right a s c ih =>
    cases a
    intro d hd
    cases d with
    | hole => simp only [contextCode] at hd; omega
    | left a t d => cases a; simp only [contextCode] at hd; omega
    | right a t d =>
      cases a
      have hp : Nat.pair (shapeCode s) (contextCode c) =
          Nat.pair (shapeCode t) (contextCode d) := by
        simp only [contextCode] at hd
        omega
      obtain ⟨hs, hc⟩ := Nat.pair_eq_pair.mp hp
      exact congrArg₂ (PrefixContext.right ()) (shapeCode_injective hs) (ih hc)

instance context_countable : Countable (PrefixContext Unit) := contextCode_injective.countable

/-- The actual context/stub decompositions of one fixed whole shape. -/
abbrev PrefixDecomposition (h : ℕ) (T : Shape) :=
  {d : PrefixIndex h × Shape // d.1.val.plug d.2 = T}

/-- The literal ordinal mark beneath a context's stub, in the original whole tree. -/
def decompositionTip (h : ℕ) (T : Shape) (d : PrefixDecomposition h T)
    (j : Fin d.val.2.numLeaves) : Fin T.numLeaves :=
  ⟨d.val.1.val.offset + j.val, by
    have hj := (d.val.1.val.embedTip d.val.2 j).isLt
    rw [PrefixContext.embedTip_val] at hj
    simpa only [d.property] using hj⟩

@[simp]
theorem decompositionTip_val (h : ℕ) (T : Shape) (d : PrefixDecomposition h T)
    (j : Fin d.val.2.numLeaves) :
    (decompositionTip h T d j).val = d.val.1.val.offset + j.val := rfl

/-- Every such mark gives exactly this actual prefix and residual marked tree. -/
theorem markedPrefix_decompositionTip (h : ℕ) (T : Shape) (d : PrefixDecomposition h T)
    (j : Fin d.val.2.numLeaves) :
    markedPrefix h T (decompositionTip h T d j) =
      some (d.val.1.val, ⟨d.val.2, j⟩) := by
  rcases d with ⟨⟨⟨c, hc⟩, t⟩, rfl⟩
  change markedPrefix h (c.plug t) (c.embedTip t j) = some (c, ⟨t, j⟩)
  rw [← hc]
  exact markedPrefix_embed c t j

/-- Distinct decomposition/remaining-mark pairs are distinct original marks. -/
theorem decompositionTip_injective (h : ℕ) (T : Shape) :
    Function.Injective (fun d : Σ d : PrefixDecomposition h T, Fin d.val.2.numLeaves ↦
      decompositionTip h T d.1 d.2) := by
  rintro ⟨⟨⟨⟨c, hc⟩, s⟩, hs⟩, i⟩ ⟨⟨⟨⟨d, hd⟩, t⟩, ht⟩, j⟩ hij
  have he := congrArg (markedPrefix h T) hij
  rw [markedPrefix_decompositionTip, markedPrefix_decompositionTip] at he
  have hp := Prod.mk.inj (Option.some.inj he)
  dsimp only at hp
  cases hp.1
  cases hp.2
  rfl

instance decompositionMarks_finite (h : ℕ) (T : Shape) :
    Finite (Σ d : PrefixDecomposition h T, Fin d.val.2.numLeaves) :=
  Finite.of_injective _ (decompositionTip_injective h T)

instance decomposition_finite (h : ℕ) (T : Shape) : Finite (PrefixDecomposition h T) :=
  Finite.of_injective
    (fun d : PrefixDecomposition h T ↦ (⟨d, ⟨0, d.val.2.numLeaves_pos⟩⟩ :
      Σ d : PrefixDecomposition h T, Fin d.val.2.numLeaves))
    (fun _ _ he ↦ congrArg Sigma.fst he)

/-- The image is the algorithm's surviving-mark event, including h=0 and early tips. -/
theorem range_decompositionTip (h : ℕ) (T : Shape) :
    Set.range (fun d : Σ d : PrefixDecomposition h T, Fin d.val.2.numLeaves ↦
      decompositionTip h T d.1 d.2) = {i | markedPrefix h T i ≠ none} := by
  ext i
  constructor
  · rintro ⟨⟨d, j⟩, rfl⟩
    rw [mem_ofPred_eq, markedPrefix_decompositionTip]
    exact Option.some_ne_none _
  · intro hi
    rcases hq : markedPrefix h T i with _ | ⟨c, t, j⟩
    · exact False.elim (hi hq)
    · obtain ⟨hc, hT, hv⟩ := markedPrefix_spec h T i c ⟨t, j⟩ hq
      refine ⟨⟨⟨⟨⟨c, hc.symm⟩, t⟩, hT.symm⟩, j⟩, ?_⟩
      apply Fin.ext
      exact hv.symm

/-- The sum of actual remaining-leaf fractions is exactly the surviving event. -/
theorem uniformTip_survival_partition (h : ℕ) (T : Shape) :
    (uniformTip T).toMeasure {i | markedPrefix h T i ≠ none} =
      ∑' d : PrefixDecomposition h T, (d.val.2.numLeaves : ℝ≥0∞) / T.numLeaves := by
  classical
  let _ := Fintype.ofFinite (PrefixDecomposition h T)
  let f := fun d : Σ d : PrefixDecomposition h T, Fin d.val.2.numLeaves ↦
    decompositionTip h T d.1 d.2
  have hc : Fintype.card (Set.range f) =
      ∑ d : PrefixDecomposition h T, d.val.2.numLeaves := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      (Fintype.card_congr (Equiv.ofInjective f (decompositionTip_injective h T))).symm
  rw [← range_decompositionTip, uniformTip,
    PMF.toMeasure_uniformOfFintype_apply _ (Set.to_countable _).measurableSet]
  change (Fintype.card (Set.range f) : ℝ≥0∞) / Fintype.card (Fin T.numLeaves) = _
  rw [hc, Fintype.card_fin, Nat.cast_sum, tsum_fintype]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- These are disjoint actual mark fibers, so no probability mass is invented. -/
theorem surviving_fractions_le_one (h : ℕ) (T : Shape) :
    (∑' d : PrefixDecomposition h T, (d.val.2.numLeaves : ℝ≥0∞) / T.numLeaves) ≤ 1 := by
  rw [← uniformTip_survival_partition]
  exact prob_le_one

/-- Early-tip marks are precisely the complementary cemetery event. -/
theorem uniformTip_survival_add_cemetery (h : ℕ) (T : Shape) :
    (∑' d : PrefixDecomposition h T, (d.val.2.numLeaves : ℝ≥0∞) / T.numLeaves) +
      (uniformTip T).toMeasure {i | markedPrefix h T i = none} = 1 := by
  rw [← uniformTip_survival_partition]
  have he : {i | markedPrefix h T i ≠ none} =
      {i | markedPrefix h T i = none}ᶜ := rfl
  rw [he, add_comm]
  exact prob_add_prob_compl (Set.to_countable _).measurableSet

end WP.V5.BC

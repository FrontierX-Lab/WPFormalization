import Papers.WP.Proof.Local.FiniteFactorial.SubsetInversion
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding

/-! Actual injective ordered tuples, their literal range, and the j! fiber
multiplicity. These are the same tuple types used by orderedFactorialMeasure. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators
universe u
namespace WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Factorial
variable {α : Type u} [DecidableEq α]

abbrev OrderedTuple (s : Finset α) (j : ℕ) :=
  {t : Fin j → s // Function.Injective t}

instance orderedTupleFintype (s : Finset α) (j : ℕ) : Fintype (OrderedTuple s j) :=
  Fintype.ofFinite _

def orderedTupleEmbeddingEquiv (s : Finset α) (j : ℕ) :
    OrderedTuple s j ≃ (Fin j ↪ s) where
  toFun t := ⟨t.val, t.property⟩
  invFun e := ⟨e, e.injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq α] in
theorem orderedTuple_card (s : Finset α) (j : ℕ) :
    Fintype.card (OrderedTuple s j) = s.card.descFactorial j := by
  rw [Fintype.card_congr (orderedTupleEmbeddingEquiv s j), Fintype.card_embedding_eq]
  simp

def tupleRange {s : Finset α} {j : ℕ} (t : OrderedTuple s j) : Finset α :=
  Finset.univ.image (fun i => (t.val i).val)

theorem tupleRange_subset {s : Finset α} {j : ℕ} (t : OrderedTuple s j) :
    tupleRange t ⊆ s := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact (t.val i).property

theorem tupleRange_card {s : Finset α} {j : ℕ} (t : OrderedTuple s j) :
    (tupleRange t).card = j := by
  rw [tupleRange, Finset.card_image_of_injective]
  · simp
  · exact Subtype.val_injective.comp t.property

def tupleRangeCard {s : Finset α} {j : ℕ} (t : OrderedTuple s j) :
    {v // v ∈ s.powersetCard j} :=
  ⟨tupleRange t, Finset.mem_powersetCard.mpr ⟨tupleRange_subset t, tupleRange_card t⟩⟩

def tupleEquivRange {s : Finset α} {j : ℕ} (t : OrderedTuple s j)
    (v : Finset α) (hv : tupleRange t = v) : Fin j ≃ v :=
  Equiv.ofBijective
    (fun i => ⟨(t.val i).val, by
      rw [← hv]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨by
      intro i k h
      exact t.property (Subtype.ext (congrArg (fun x : v => x.val) h)), by
      intro x
      have hx : x.val ∈ tupleRange t := by rw [hv]; exact x.property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
      exact ⟨i, Subtype.ext hi⟩⟩

def tupleOfEquiv {s : Finset α} {j : ℕ} (v : Finset α) (hv : v ⊆ s)
    (e : Fin j ≃ v) : OrderedTuple s j :=
  ⟨fun i => ⟨(e i).val, hv (e i).property⟩, by
    intro i k h
    exact e.injective (Subtype.ext (congrArg (fun x : s => x.val) h))⟩

theorem tupleRange_tupleOfEquiv {s : Finset α} {j : ℕ} (v : Finset α)
    (hv : v ⊆ s) (e : Fin j ≃ v) : tupleRange (tupleOfEquiv v hv e) = v := by
  ext a
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (e i).property
  · intro ha
    obtain ⟨i, hi⟩ := e.surjective ⟨a, ha⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩

def tupleFiberEquiv {s : Finset α} {j : ℕ} (v : {v // v ∈ s.powersetCard j}) :
    {t : OrderedTuple s j // tupleRangeCard t = v} ≃ (Fin j ≃ v.val) where
  toFun t := tupleEquivRange t.val v.val (congrArg Subtype.val t.property)
  invFun e := ⟨tupleOfEquiv v.val (Finset.mem_powersetCard.mp v.property).1 e,
    Subtype.ext (tupleRange_tupleOfEquiv v.val
      (Finset.mem_powersetCard.mp v.property).1 e)⟩
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rfl
  right_inv e := by
    ext i
    rfl

theorem tupleFiber_card {s : Finset α} {j : ℕ}
    (v : {v // v ∈ s.powersetCard j}) :
    Fintype.card {t : OrderedTuple s j // tupleRangeCard t = v} = j.factorial := by
  rw [Fintype.card_congr (tupleFiberEquiv v)]
  have hv : Fintype.card (Fin j) = Fintype.card v.val := by
    simpa using (Finset.mem_powersetCard.mp v.property).2.symm
  simpa using Fintype.card_equiv (Fintype.equivOfCardEq hv)

theorem sum_orderedTuples (s : Finset α) (j : ℕ) (H : Finset α → ℝ) :
    (∑ t : OrderedTuple s j, H (tupleRange t)) =
      (j.factorial : ℝ) * ∑ v ∈ s.powersetCard j, H v := by
  classical
  calc
    _ = ∑ v : {v // v ∈ s.powersetCard j},
        ∑ _t : {t : OrderedTuple s j // tupleRangeCard t = v}, H v.val := by
      exact (Fintype.sum_fiberwise' tupleRangeCard (fun v => H v.val)).symm
    _ = ∑ v : {v // v ∈ s.powersetCard j}, (j.factorial : ℝ) * H v.val := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [Finset.sum_const, Finset.card_univ, tupleFiber_card, nsmul_eq_mul]
    _ = _ := by rw [← Finset.mul_sum]; congr 1; exact Finset.sum_attach _ _

end WP.V5.Local.Factorial.InversionProof

import Papers.WP.Proof.Tight.JointCuspCriterion
/-! A measurable division of the exact obstruction event by its new
protected end and the other free cusps inside the planar side. Lengths
are compared first. A fixed finite order resolves equal infima. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspCells

open Set Function MeasureTheory
open scoped ENNReal

section Finite

variable {I X : Type*} [Fintype I] [MeasurableSpace X]
    (S : Set X) (f : I → X → ℝ≥0∞)

def rank (i : I) := Fintype.equivFin I i

def cell (i : I) : Set X := S ∩
  {x | (∀ j, f i x ≤ f j x) ∧ ∀ j, rank j < rank i → f i x < f j x}

lemma measurable_cell (hs : MeasurableSet S) (h : ∀ i, Measurable (f i)) (i : I) :
    MeasurableSet (cell S f i) := by
  apply hs.inter
  rw [ofPred_and, ofPred_forall, ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter (fun j => measurableSet_le (h i) (h j)))
    (MeasurableSet.iInter ?_)
  intro j
  by_cases hji : rank j < rank i
  · simp only [hji, true_implies]
    exact measurableSet_lt (h i) (h j)
  simp [hji]

omit [MeasurableSpace X] in
lemma disjoint : Pairwise (Function.onFun Disjoint (cell S f)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨_, h₁, h₁'⟩ ⟨_, h₂, h₂'⟩
  have hne : rank i ≠ rank j := (Fintype.equivFin I).injective.ne hij
  rcases lt_or_gt_of_ne hne with h|h
  · exact (h₂' _ h).not_ge (h₁ _)
  exact (h₁' _ h).not_ge (h₂ _)

omit [MeasurableSpace X] in
lemma cover (h : ∀ x ∈ S, ∃ i, f i x < ⊤) : S = ⋃ i, cell S f i := by
  classical
  ext x
  rw [Set.mem_iUnion]
  refine ⟨?_, fun ⟨i, hi⟩ => hi.1⟩
  intro hx
  obtain ⟨k, _⟩ := h x hx
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => f i x)
    ⟨k, Finset.mem_univ k⟩
  let T := Finset.univ.filter (fun j => f j x = f i x)
  obtain ⟨a, ha, hm⟩ := T.exists_min_image rank ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have h₁ (j) : f a x ≤ f j x :=
    (Finset.mem_filter.mp ha).2.trans_le (hi _ (Finset.mem_univ j))
  refine ⟨a, hx, h₁, ?_⟩
  intro j hj
  apply (h₁ j).lt_of_ne
  intro h'
  exact hj.not_ge (hm j (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, h'.symm.trans (Finset.mem_filter.mp ha).2⟩))

theorem mass (μ : Measure X) (hμ : μ S ≠ ⊤) (hs : MeasurableSet S)
    (hf : ∀ i, Measurable (f i)) (h : ∀ x ∈ S, ∃ i, f i x < ⊤) :
    (μ S).toReal = ∑ i, (μ (cell S f i)).toReal := by
  have he := measureReal_iUnion_fintype (μ := μ) (disjoint S f) (measurable_cell S f hs hf)
    (fun _ => ne_top_of_le_ne_top hμ (measure_mono Set.inter_subset_left))
  rw [← cover S f h] at he
  exact he

end Finite

section Infimum

variable {X C : Type*} [MeasurableSpace X] [Countable C]
    (L : C → X → ℝ) (u : ℝ) (H : C → Prop)

def score (x : X) : ℝ≥0∞ := by
  classical
  exact ⨅ c, if H c ∧ L c x ∈ Ioc 0 u then ENNReal.ofReal (L c x) else ⊤

lemma measurable_score (h : ∀ c, Measurable (L c)) : Measurable (score L u H) := by
  classical
  unfold score
  refine Measurable.iInf (fun c => Measurable.ite ?_ (h c).ennreal_ofReal measurable_const)
  by_cases h' : H c
  · simp only [h', true_and]
    exact (h c) measurableSet_Ioc
  simp [h']

omit [MeasurableSpace X] [Countable C] in
lemma score_finite (x : X) :
    score L u H x < ⊤ ↔ ∃ c, H c ∧ L c x ∈ Ioc 0 u := by
  classical
  unfold score
  rw [iInf_lt_iff]
  apply exists_congr
  intro c
  split
  · exact iff_of_true ENNReal.ofReal_lt_top ‹_›
  exact iff_of_false (lt_irrefl _) ‹_›

end Infimum

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.V5.Local.Statements
open Protected CuspPartition CuspDefect

section Actual

variable {g p : ℕ} (hs : Stable g p) (k : ℕ) (L : Fin p → ℝ)

lemma more_stable (j : ℕ) (h : Stable g p) : Stable g (p + (j + 1)) := by
  unfold Stable at h ⊢
  omega

local notation "N" => p + (k + 1)
local notation "R" => actualWPReference g N (more_stable k hs)
local notation "P" => actualWPPeripheral g N (more_stable k hs)
local notation "A" => Fin.append L (fun _ : Fin (k + 1) => 0)
local notation "S" => obstruction g N A p
local notation "V" => Fin p × Finset (Fin k)

def candidate (v : V) (c : Cycle P) : Prop := by
  let l := classicalLift (Deck (R).val) (R).val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck (R).val) (R).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R).val) (R).val.property.2
  exact ∃ b : Fin 1 → PSLAxis (R).val, ∃ hb : IsSimpleCut (R).val b,
    referenceUnorientedWord (b 0).deck = c.val ∧
    let D := diagram l P b hb
    IsPartition D p (Fin.castAdd (k + 1) v.1) (Fin.natAdd p 0) ∧
    ∀ a : Fin k, a ∈ v.2 ↔
      D.cuspVertex (Fin.natAdd p a.succ) = D.cuspVertex (Fin.castAdd (k + 1) v.1)

def length (c : Cycle P) (X : actualWPModuli g N A) : ℝ :=
  cycleLength (marking g N A X) c

def value (v : V) : actualWPModuli g N A → ℝ≥0∞ :=
  score (length hs k L) (L v.1) (candidate hs k v)

def region (v : V) := cell S (value hs k L) v

def volume (v : V) := (actualWPModuliMeasure g N A (region hs k L v)).toReal

lemma value_measurable (hL : ∀ i, 0 ≤ L i) (v : V) : Measurable (value hs k L v) := by
  apply measurable_score
  intro c
  exact (measurable_cycleLength c).comp
    (exists_marking g N (more_stable k hs) A (append_nonneg L hL (k + 1))).choose_spec.1

lemma region_measurable (hL : ∀ i, 0 ≤ L i) (v : V) : MeasurableSet (region hs k L v) :=
  measurable_cell S _ (measurable_obstruction _ _ _ _) (value_measurable hs k L hL) v

lemma finite_iff (X : actualWPModuli g N A) :
    X ∈ S ↔ X ∈ admissible g N A (p + 1) ∧ ∃ v : V, value hs k L v X < ⊤ := by
  let l := classicalLift (Deck (R).val) (R).val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck (R).val) (R).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R).val) (R).val.property.2
  rw [CuspCriterion.criterion hs L k X l]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i, c, ht, b, hb, he, hp⟩
    let D := diagram l P b hb
    let J := Finset.univ.filter fun a : Fin k =>
      D.cuspVertex (Fin.natAdd p a.succ) = D.cuspVertex (Fin.castAdd (k + 1) i)
    refine ⟨(i, J), (score_finite (length hs k L) (L i)
      (candidate hs k (i, J)) X).mpr ⟨c, ?_, ht⟩⟩
    exact ⟨b, hb, he, hp, fun a => by
      change a ∈ J ↔ D.cuspVertex (Fin.natAdd p a.succ) = D.cuspVertex (Fin.castAdd (k + 1) i)
      simp [J]⟩
  rintro ⟨v, hv⟩
  obtain ⟨c, ⟨b, hb, he, hp, _⟩, ht⟩ :=
    (score_finite (length hs k L) (L v.1) (candidate hs k v) X).mp hv
  exact ⟨v.1, c, ht, b, hb, he, hp⟩

theorem hit (v : V) (X : actualWPModuli g N A) (h : X ∈ region hs k L v) :
    ∃ c : Cycle P, candidate hs k v c ∧ length hs k L c X ∈ Ioc 0 (L v.1) := by
  obtain ⟨j, hj⟩ := ((finite_iff hs k L X).mp h.1).2
  exact (score_finite (length hs k L) (L v.1) (candidate hs k v) X).mp
    ((h.2.1 j).trans_lt hj)

theorem split_mass (hL : ∀ i, 0 ≤ L i) :
    defect g N A p = ∑ i, ∑ J, volume hs k L (i, J) := by
  have h := mass S (value hs k L) (actualWPModuliMeasure g N A)
    (full_finite (more_stable k hs) (append_nonneg L hL _) S)
    (measurable_obstruction g N A p) (value_measurable hs k L hL)
    (fun X hx => ((finite_iff hs k L X).mp hx).2)
  rw [Fintype.sum_prod_type] at h
  exact h

end Actual

end WP.V5.GenuineChildCut.CuspCells
end

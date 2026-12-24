import Papers.WP.Proof.Tight.JointCuspAxisTest
import Papers.WP.Proof.Tight.JointCuspTag

/-! A shortest eligible cut on the mother surface forces tightness on
each of the two labelled children off their common equal-length event. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspParent
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

variable {p k : ℕ} {R S : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))} (L : Fin p → ℝ) (i : Fin p)
  (J : Finset (Fin k))

local notation "A₀" => Fin.append L (fun _ : Fin (k + 1) => (0 : ℝ))
local notation "a₀" j:max => Fin.castAdd (k + 1) j
local notation "b₀" j:max => Fin.natAdd p (Fin.succ j)

def Selected (ρ : MarkedRepresentation P (A₀)) (u : PSLAxis R.val) (t : ℝ) : Prop :=
  Minimum L t ρ ∧ t ≤ L i ∧ word P p u.deck = word P p (P.generator (a₀ i)) ∧
  ∀ y : ActualSimpleOriginalCurve R.val,
    Disjoint (pslAxisTrace R.val u) (pslAxisTrace R.val y.val) → t ≠ len ρ y

lemma strict (ρ : MarkedRepresentation P (A₀)) (u : PSLAxis R.val) (t : ℝ)
    (h : Selected L i ρ u t) (j : Fin p) (y : ActualSimpleOriginalCurve R.val)
    (he : word P (p + 1) y.val.deck = word P (p + 1) (P.generator (a₀ j))) :
    L j < len ρ y := by
  by_contra! hn
  refine internal P y ⟨a₀ j, (h.1.1 (a₀ j) ?_ (cycle P y) he ?_).symm⟩
  · rw [Fin.append_left]
    exact (positive ρ y).trans_le hn
  rw [Fin.append_left, length_eq]
  exact hn

lemma seam (ρ : MarkedRepresentation P (A₀)) (u : PSLAxis R.val) (t : ℝ)
    (h : Selected L i ρ u t) (y : ActualSimpleOriginalCurve R.val)
    (hd : Disjoint (pslAxisTrace R.val u) (pslAxisTrace R.val y.val))
    (he : word P p y.val.deck = word P p u.deck) :
    t < len ρ y := by
  by_contra! hn
  have hl := h.1.2 i y (he.trans h.2.2.1) (hn.trans h.2.1)
  exact h.2.2.2 y hd (le_antisymm hl hn)

section Labels

variable {n q r : ℕ} (B : Fin n → ℝ) (Q : PeripheralSystem S.val n)
  (e : Fin (q + r) ≃ Fin n) (j : Deck S.val →* Deck R.val)

def Labels (P : PeripheralSystem R.val (p + (k + 1))) (u : PSLAxis R.val) (t : ℝ) : Prop :=
  (∀ d : Fin r, ∃ f : Fin k, pslConjugateOrInverse (P.generator (b₀ f))
    (j (Q.generator (e (Fin.natAdd q d))))) ∧
  ∀ d : Fin q, let w := e (Fin.castAdd r d)
    B w = 0 ∨
      (∃ s : Fin p, B w = L s ∧ pslConjugateOrInverse (P.generator (a₀ s)) (j (Q.generator w))) ∨
      (B w = t ∧ pslConjugateOrInverse u.deck (j (Q.generator w)))

lemma through (P : PeripheralSystem R.val (p + (k + 1))) (u : PSLAxis R.val) (t : ℝ)
    (h : Labels L B Q e j P u t)
    (x : ActualSimpleOriginalCurve S.val) (w : Fin n)
    (hx : word (CuspMask.rename Q e) q x.val.deck =
      word (CuspMask.rename Q e) q (Q.generator w))
    (m : ℕ) (hm : m ≤ p + 1) (z : Deck R.val)
    (hz : pslConjugateOrInverse z (j (Q.generator w))) :
    word P m (j x.val.deck) = word P m z := by
  have hf (d : Fin (q + r)) (hd : q ≤ d.val) :
      word P m (j ((CuspMask.rename Q e).generator d)) = word P m 1 := by
    induction d using Fin.addCases with
    | left d => simp at hd; omega
    | right d =>
      obtain ⟨s, hs⟩ := h.1 d
      have hh : word P m (j (Q.generator (e (Fin.natAdd q d)))) =
          word P m (P.generator (b₀ s)) :=
        Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hs))
      refine hh.trans ((word_one _ _ _).mpr (Subgroup.subset_normalClosure ?_))
      exact ⟨b₀ s, by simp; omega, rfl⟩
  have h₁ : word P m (j x.val.deck) = word P m (j (Q.generator w)) :=
    CuspTransfer.descend j q m hf (a := referenceUnorientedWord x.val.deck)
      (b := referenceUnorientedWord (Q.generator w)) hx
  exact h₁.trans (Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hz)))

lemma child (ρ : MarkedRepresentation P (A₀)) (u : PSLAxis R.val) (t : ℝ)
    (h : Selected L i ρ u t) (hQ : Labels L B Q e j P u t)
    (hs : ∀ x : ActualSimpleOriginalCurve S.val, ∃ y : ActualSimpleOriginalCurve R.val,
      y.val.deck = j x.val.deck ∧ Disjoint (pslAxisTrace R.val u) (pslAxisTrace R.val y.val))
    (τ : MarkedRepresentation Q B) (hτ : τ.val = restrictMarkedHolonomy j ρ.val) :
    Tight e τ := by
  intro d x hx
  obtain ⟨y, hy, hd⟩ := hs x
  have hlen : len ρ y = len τ x := by
    unfold len
    rw [hy, hτ]
    rfl
  change word (CuspMask.rename Q e) q x.val.deck =
    word (CuspMask.rename Q e) q (Q.generator (e (Fin.castAdd r d))) at hx
  rcases hQ.2 d with hB | ⟨s, hB, hZ⟩ | ⟨hB, hZ⟩
  · rw [hB]
    exact positive τ x
  · rw [hB, ← hlen]
    apply strict L i ρ u t h s y
    rw [hy]
    exact through L B Q e j P u t hQ x _ hx _ le_rfl _ hZ
  rw [hB, ← hlen]
  apply seam L i ρ u t h y hd
  rw [hy]
  exact through L B Q e j P u t hQ x _ hx _ (Nat.le_succ _) _ hZ

end Labels

variable (g : ℕ) (x : PositiveLengths 1) (u : Fin 1 → PSLAxis R.val)
  (j : Deck S.val →* Deck R.val)
local notation "D" => cut g i J
local notation "B₀" c:max => CuspKernel.lengths g i J L x c

lemma inner_labels (Q : PeripheralSystem S.val ((D).boundaryCount 0))
    (h : CuspTag.Side P u (D) 0 Q j) :
    Labels L (B₀ 0) Q (inner g i J) j P (u 0) (x.val 0) := by
  constructor
  · intro d
    let v := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm d
    have ho : inner g i J (Fin.natAdd 3 d) =
        Fintype.equivFin ((D).Boundary 0) (inTag g i J (.inr v)) := by
      rw [CuspShore.inner, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
      rfl
    rw [ho]
    exact ⟨v.val, h.1 ⟨b₀ v.val, by simp [v.property]⟩⟩
  intro d
  dsimp only
  have hl : (B₀ 0) (inner g i J (Fin.castAdd J.card d)) =
      CuspGluing.sphere (L i) (x.val 0) d := by
    simpa only [CuspKernel.lengths, comp_apply, Fin.append_left] using
      congrFun (inner_lengths g i J L x.val) (Fin.castAdd J.card d)
  have ho : inner g i J (Fin.castAdd J.card d) =
      Fintype.equivFin ((D).Boundary 0) (inTag g i J (.inl d)) := by
    rw [CuspShore.inner, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  rw [hl, ho]
  fin_cases d
  · exact Or.inr (Or.inl ⟨i, rfl, h.1 ⟨a₀ i, by simp⟩⟩)
  · exact Or.inr (Or.inr ⟨rfl, h.2.1 (edge g i J 0)⟩)
  · exact Or.inl rfl

lemma outer_labels (Q : PeripheralSystem S.val ((D).boundaryCount 1))
    (h : CuspTag.Side P u (D) 1 Q j) :
    Labels L (B₀ 1) Q (outer g i J) j P (u 0) (x.val 0) := by
  constructor
  · intro d
    let v := (Fintype.equivFinOfCardEq (show Fintype.card ↥(Jᶜ) = k - J.card by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])).symm d
    have ho : outer g i J (Fin.natAdd p d) =
        Fintype.equivFin ((D).Boundary 1) (outTag g i J (.inr v)) := by
      rw [outer, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
      rfl
    rw [ho]
    exact ⟨v.val, h.1 ⟨b₀ v.val, by simp [Finset.mem_compl.mp v.property]⟩⟩
  intro d
  dsimp only
  have hl : (B₀ 1) (outer g i J (Fin.castAdd (k - J.card) d)) =
      Function.update L i (x.val 0) d := by
    simpa only [CuspKernel.lengths, comp_apply, Fin.append_left] using
      congrFun (outer_lengths g i J L x.val) (Fin.castAdd (k - J.card) d)
  have ho : outer g i J (Fin.castAdd (k - J.card) d) =
      Fintype.equivFin ((D).Boundary 1) (outTag g i J (.inl d)) := by
    rw [outer, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
    rfl
  rw [hl, ho]
  by_cases he : d = i
  · subst d
    rw [Function.update_self, outTag, dite_eq_left rfl]
    exact Or.inr (Or.inr ⟨rfl, h.2.1 (edge g i J 1)⟩)
  rw [Function.update_of_ne he, outTag, dite_eq_right he]
  exact Or.inr (Or.inl ⟨d, rfl, h.1 ⟨a₀ d, by simp [he]⟩⟩)

lemma inner_tight (Q : PeripheralSystem S.val ((D).boundaryCount 0))
    (h : CuspTag.Side P u (D) 0 Q j)
    (ρ : MarkedRepresentation P (A₀)) (hρ : Selected L i ρ (u 0) (x.val 0))
    (τ : MarkedRepresentation Q (B₀ 0)) (hτ : τ.val = restrictMarkedHolonomy j ρ.val) :
    Tight (inner g i J) τ := by
  refine child L i _ _ _ _ ρ _ _ hρ (inner_labels L i J g x u j Q h) ?_ τ hτ
  intro v
  obtain ⟨w, hw, hd⟩ := h.2.2 v
  exact ⟨w, hw, hd 0⟩

lemma outer_tight (Q : PeripheralSystem S.val ((D).boundaryCount 1))
    (h : CuspTag.Side P u (D) 1 Q j)
    (ρ : MarkedRepresentation P (A₀)) (hρ : Selected L i ρ (u 0) (x.val 0))
    (τ : MarkedRepresentation Q (B₀ 1)) (hτ : τ.val = restrictMarkedHolonomy j ρ.val) :
    Tight (outer g i J) τ := by
  refine child L i _ _ _ _ ρ _ _ hρ (outer_labels L i J g x u j Q h) ?_ τ hτ
  intro v
  obtain ⟨w, hw, hd⟩ := h.2.2 v
  exact ⟨w, hw, hd 0⟩

end WP.V5.GenuineChildCut.CuspParent
end

import Papers.WP.Proof.Tight.JointCuspCarry
import Papers.WP.Proof.Tight.JointCuspPaint
import Papers.WP.Proof.Tight.JointCuspInner

/-! Detecting the outer filled projection with glued vertex representations. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspOuter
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

open CuspInner CuspDescent CuspParent CuspPartition WP.V5.CutComponentFamily
open CuspCarry PantsHolonomy

variable {p k : ℕ} {R : CofiniteSurfaceGroup} {S : Fin 2 → CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))}
  (L : Fin p → ℝ) (g : ℕ) (i : Fin p) (J : Finset (Fin k))
  (Q : ∀ c, PeripheralSystem (S c).val ((cut g i J).boundaryCount c))
  (j : ∀ c, Deck (S c).val →* Deck R.val)
  (u : Fin 1 → PSLAxis R.val)

local notation "D" => cut g i J
local notation "A₀" => Fin.append L (fun _ : Fin (k + 1) => (0 : ℝ))
local notation "a₀" r:max => Fin.castAdd (k + 1) r
local notation "b₀" r:max => Fin.natAdd p (Fin.succ r)
local notation "L₀" => inner g i J
local notation "L₁" => outer g i J
local notation "U₀" => CuspMask.rename (Q 0) (L₀)
local notation "U₁" => CuspMask.rename (Q 1) (L₁)
local notation "α" d:max => Fin.castAdd J.card (d : Fin 3)
local notation "β" d:max => Fin.castAdd (k - J.card) d

lemma in_label (d : Fin 3) :
    (L₀) (α d) = Fintype.equivFin ((D).Boundary 0) (inTag g i J (.inl d)) := by
  rw [CuspShore.inner, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma out_label (d : Fin p) :
    (L₁) (β d) = Fintype.equivFin ((D).Boundary 1) (outTag g i J (.inl d)) := by
  rw [outer, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma pair (he : Extend (D) S Q j) (φ : Deck (S 0).val →* D3) (ψ : Deck (S 1).val →* D3)
    (q : Prop) (hφ : IsConj (φ ((U₀).generator (α 1))) (code q))
    (hψ : IsConj (ψ ((U₁).generator (β i))) (code q)) :
    ∃ F : Deck R.val →* D3, (∀ x, F (j 0 x) = 1 ↔ φ x = 1) ∧
      (∀ x, F (j 1 x) = 1 ↔ ψ x = 1) := by
  let f : ∀ c : Fin 2, Deck (S c).val →* D3 :=
    Fin.cases φ (Fin.cases ψ (fun d => Fin.elim0 d))
  obtain ⟨F, hF⟩ := he f (fun _ => q) (by
    intro c s
    rw [edge_unique g i J c s]
    fin_cases c
    · change IsConj (φ ((Q 0).generator ((L₀) (α 1)))) (code q) at hφ
      rw [in_label] at hφ
      exact hφ
    change IsConj (ψ ((Q 1).generator ((L₁) (β i)))) (code q) at hψ
    rw [out_label, outTag, dite_eq_left rfl] at hψ
    exact hψ)
  exact ⟨F, hF 0, hF 1⟩

lemma inner_free (h₀ : CuspTag.Side P u (D) 0 (Q 0) (j 0))
    (z : Fin (3 + J.card)) (hz : 2 ≤ z.val) :
    word P p (j 0 ((U₀).generator z)) = word P p 1 := by
  have hk (d : Fin (k + 1))
      (hd : pslConjugateOrInverse (P.generator (Fin.natAdd p d)) (j 0 ((U₀).generator z))) :
      word P p (j 0 ((U₀).generator z)) = word P p 1 :=
    Eq.trans (b := word P p (P.generator (Fin.natAdd p d)))
      (Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hd)))
      ((word_one P p _).mpr (Subgroup.subset_normalClosure ⟨Fin.natAdd p d, by simp, rfl⟩))
  induction z using Fin.addCases with
  | left z =>
    have hz' : z = 2 := by simp only [Fin.val_castAdd] at hz; omega
    subst z
    apply hk 0
    change pslConjugateOrInverse _ (j 0 ((Q 0).generator ((L₀) (α 2))))
    rw [in_label]
    exact h₀.1 ⟨Fin.natAdd p 0, distinguished g i J⟩
  | right z =>
    let v := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm z
    apply hk v.val.succ
    change pslConjugateOrInverse _ (j 0 ((Q 0).generator ((L₀) (Fin.natAdd 3 z))))
    rw [CuspShore.inner, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
    exact h₀.1 ⟨b₀ v.val, by simp [v.property]⟩

lemma ink (hs : Stable g p) (E : ReferencePants R P g)
    (h₀ : CuspTag.Side P u (D) 0 (Q 0) (j 0)) (hw : Wall i P (u 0))
    (T : ReferencePants (S 0) (Q 0) 0) (q : Prop) :
    ∃ φ : Deck (S 0).val →* D3,
      IsConj (φ ((U₀).generator (α 1))) (code q) ∧
      (∀ a, 2 ≤ a.val → φ ((U₀).generator a) = 1) ∧ (q → ∀ a, φ a = 1) := by
  by_cases h : q
  · rw [code_true h]
    exact ⟨1, IsConj.refl _, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [code_false h]
  have hn : word (U₀) 2 ((U₀).generator (α 1)) ≠ word (U₀) 2 1 := by
    intro he
    have hq : word P p (j 0 ((U₀).generator (α 1))) = word P p (j 0 1) :=
      CuspTransfer.descend (j 0) 2 p (inner_free g i J Q j u h₀)
        (a := referenceUnorientedWord ((U₀).generator (α 1))) (b := referenceUnorientedWord 1) he
    have hj : word P p (u 0).deck = word P p (j 0 ((U₀).generator (α 1))) := by
      change word P p _ = word P p (j 0 ((Q 0).generator ((L₀) (α 1))))
      rw [in_label]
      exact Quot.sound (Or.inl (h₀.2.1 (edge g i J 0)))
    rw [map_one] at hq
    exact protected_nonzero hs P E i (hw.1.symm.trans (hj.trans hq))
  let l := classicalLift (Deck (S 0).val) (S 0).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (S 0).val) (S 0).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (S 0).val) (S 0).val.property.2
  obtain ⟨φ, hφ, hp⟩ := CuspPaint.free l (U₀) (reindexReferencePants (Q 0) (L₀) T) 2 _ hn
  exact ⟨φ, hφ, hp, fun h' => (h h').elim⟩

set_option maxHeartbeats 1300000 in
-- Split the free punctures by their original positions on the two labelled chambers.
lemma joint (hs : Stable g p) (E : ReferencePants R P g)
    (h₀ : CuspTag.Side P u (D) 0 (Q 0) (j 0)) (hw : Wall i P (u 0))
    (h₁ : CuspTag.Side P u (D) 1 (Q 1) (j 1))
    (T : ReferencePants (S 0) (Q 0) 0) (he : Extend (D) S Q j)
    (r : Fin p) (ψ : Deck (S 1).val →* D3)
    (hz : ∀ a, p ≤ a.val → ψ ((U₁).generator a) = 1)
    (hcode : ∃ q : Prop, IsConj (ψ ((U₁).generator (β i))) (code q))
    (hr : ψ ((U₁).generator (β r)) = 1) :
    ∃ F : Deck R.val →* D3, (∀ a, p ≤ a.val → F (P.generator a) = 1) ∧
      F (P.generator (a₀ r)) = 1 ∧ ∀ x, F (j 1 x) = 1 ↔ ψ x = 1 := by
  obtain ⟨q, hq⟩ := hcode
  obtain ⟨φ, hφ, hf, hall⟩ := ink g i J Q j u hs E h₀ hw T q
  obtain ⟨F, hF, hG⟩ := pair g i J Q j he φ ψ q hφ hq
  refine ⟨F, ?_, ?_, hG⟩
  · intro a ha
    induction a using Fin.addCases with
    | left a => simp at ha; omega
    | right a =>
      induction a using Fin.cases with
      | zero =>
        apply PantsLeaf.conjugate F (pslConjugateOrInverse_equivalence.symm
          (h₀.1 ⟨Fin.natAdd p 0, distinguished g i J⟩))
        apply (hF _).mpr
        have hh := hf (α 2) (by simp)
        change φ ((Q 0).generator ((L₀) (α 2))) = 1 at hh
        rw [in_label] at hh
        exact hh
      | succ a =>
        by_cases h : a ∈ J
        · let d := Fintype.equivFinOfCardEq (Fintype.card_coe J)
          let v : ↥J := ⟨a, h⟩
          apply PantsLeaf.conjugate F (pslConjugateOrInverse_equivalence.symm
            (h₀.1 ⟨b₀ a, by simp [h]⟩))
          apply (hF _).mpr
          have hh := hf (Fin.natAdd 3 (d v)) (by simp; omega)
          change φ ((Q 0).generator ((L₀) (Fin.natAdd 3 (d v)))) = 1 at hh
          have hidx : (L₀) (Fin.natAdd 3 (d v)) =
              Fintype.equivFin ((D).Boundary 0) (inTag g i J (.inr v)) := by
            rw [CuspShore.inner, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
            change Fintype.equivFin _ (inTag g i J (.inr (d.symm (d v)))) = _
            rw [d.symm_apply_apply]
          rw [hidx] at hh
          exact hh
        let d := Fintype.equivFinOfCardEq (show Fintype.card ↥(Jᶜ) = k - J.card by
          rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])
        let v : ↥(Jᶜ) := ⟨a, Finset.mem_compl.mpr h⟩
        apply PantsLeaf.conjugate F (pslConjugateOrInverse_equivalence.symm
          (h₁.1 ⟨b₀ a, by simp [h]⟩))
        apply (hG _).mpr
        have hh := hz (Fin.natAdd p (d v)) (by simp)
        change ψ ((Q 1).generator ((L₁) (Fin.natAdd p (d v)))) = 1 at hh
        have hidx : (L₁) (Fin.natAdd p (d v)) =
            Fintype.equivFin ((D).Boundary 1) (outTag g i J (.inr v)) := by
          rw [outer, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
          change Fintype.equivFin _ (outTag g i J (.inr (d.symm (d v)))) = _
          rw [d.symm_apply_apply]
        rw [hidx] at hh
        exact hh
  by_cases hir : r = i
  · subst r
    apply PantsLeaf.conjugate F (pslConjugateOrInverse_equivalence.symm
      (h₀.1 ⟨a₀ i, by simp⟩))
    exact (hF _).mpr (hall ((CuspPaint.detects hq).mp hr) _)
  apply PantsLeaf.conjugate F (pslConjugateOrInverse_equivalence.symm
    (h₁.1 ⟨a₀ r, by simp [hir]⟩))
  apply (hG _).mpr
  change ψ ((Q 1).generator ((L₁) (β r))) = 1 at hr
  rw [out_label, outTag, dite_eq_right hir] at hr
  exact hr

lemma free (h₁ : CuspTag.Side P u (D) 1 (Q 1) (j 1))
    (d : Fin (p + (k - J.card))) (hd : p ≤ d.val) :
    word P p (j 1 ((U₁).generator d)) = word P p 1 := by
  induction d using Fin.addCases with
  | left d => simp at hd; omega
  | right d =>
    let v := (Fintype.equivFinOfCardEq (show Fintype.card ↥(Jᶜ) = k - J.card by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin])).symm d
    have ho : (L₁) (Fin.natAdd p d) =
        Fintype.equivFin ((D).Boundary 1) (outTag g i J (.inr v)) := by
      rw [outer, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
      rfl
    change word P p (j 1 ((Q 1).generator ((L₁) (Fin.natAdd p d)))) = _
    rw [ho]
    have hs := h₁.1 ⟨b₀ v.val, by simp [Finset.mem_compl.mp v.property]⟩
    exact Eq.trans (b := word P p (P.generator (b₀ v.val)))
      (Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hs)))
      ((word_one _ _ _).mpr (Subgroup.subset_normalClosure ⟨b₀ v.val, by simp, rfl⟩))

set_option maxHeartbeats 1200000 in
-- Test every dihedral colouring allowed by the projected outer peripheral system.
theorem project (hs : Stable g p) (E : ReferencePants R P g)
    (h₀ : CuspTag.Side P u (D) 0 (Q 0) (j 0)) (hw : Wall i P (u 0))
    (h₁ : CuspTag.Side P u (D) 1 (Q 1) (j 1)) (T : ReferencePants (S 0) (Q 0) 0)
    (T' : ReferencePants (S 1) (Q 1) g) (he : Extend (D) S Q j)
    (r : Fin p) (v : ActualSimpleOriginalCurve (S 1).val)
    (hv : word P p (j 1 v.val.deck) = word P p (P.generator (a₀ r))) :
    word (U₁) p v.val.deck = word (U₁) p ((U₁).generator (β r)) := by
  let l := classicalLift (Deck (S 1).val) (S 1).val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (S 1).val) (S 1).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (S 1).val) (S 1).val.property.2
  let b := fun _ : Fin 1 => v.val
  have hb : IsSimpleCut (S 1).val b :=
    ⟨fun _ => v.property, fun d d' hd => (hd (Subsingleton.elim d d')).elim⟩
  refine CuspPaint.forced l (U₁) (reindexReferencePants (Q 1) (L₁) T') p (β r) b hb ?_ ?_
  · intro hx
    have hq : word P p (j 1 v.val.deck) = word P p (j 1 1) :=
      CuspTransfer.descend (j 1) p p (free g i J Q j u h₁)
        (a := referenceUnorientedWord v.val.deck) (b := referenceUnorientedWord 1) hx
    rw [map_one] at hq
    exact protected_nonzero hs P E r (hv.symm.trans hq)
  intro ψ hz hq hr
  obtain ⟨F, hF, hR, hG⟩ :=
    joint g i J Q j u hs E h₀ hw h₁ T he r ψ hz (hq (β i)) hr
  exact (hG _).mp (CuspPartition.kernel P p _ _ hv F hR hF)

set_option maxHeartbeats 1500000 in
-- On the new boundary, the additional cusp precludes a violation of the old protection test.
theorem outside (hs : Stable g p) (E : ReferencePants R P g)
    (h₀ : CuspTag.Side P u (D) 0 (Q 0) (j 0)) (hw : Wall i P (u 0))
    (h₁ : CuspTag.Side P u (D) 1 (Q 1) (j 1)) (T : ReferencePants (S 0) (Q 0) 0)
    (T' : ReferencePants (S 1) (Q 1) g) (he : Extend (D) S Q j)
    (x : PositiveLengths 1) (ρ : MarkedRepresentation P (A₀))
    (τ : MarkedRepresentation (Q 1) (CuspKernel.lengths g i J L x 1))
    (hτ : τ.val = restrictMarkedHolonomy (j 1) ρ.val) (ht : Tight (L₁) τ)
    (y : ActualSimpleOriginalCurve R.val) (v : ActualSimpleOriginalCurve (S 1).val)
    (hy : pslConjugateOrInverse y.val.deck (j 1 v.val.deck)) :
    ¬ Violation L i (x.val 0) ρ y := by
  intro hbad
  obtain ⟨r, hr, hr'⟩ := witness L i _ ρ y hbad
  have hy' (m) : word P m y.val.deck = word P m (j 1 v.val.deck) := Quot.sound (Or.inl hy)
  have hv := project g i J Q j u hs E h₀ hw h₁ T T' he r v ((hy' p).symm.trans hr)
  have hlen : len ρ y = len τ v := by
    rw [CuspInner.physical L ρ y _ hy, len, hτ]
    rfl
  have hl := ht r v hv
  have hl' : CuspKernel.lengths g i J L x 1 ((L₁) (β r)) =
      Function.update L i (x.val 0) r := by
    simpa only [CuspKernel.lengths, comp_apply, Fin.append_left] using
      congrFun (outer_lengths g i J L x.val) (β r)
  rw [hl', ← hlen] at hl
  by_cases h : r = i
  · subst r
    rw [Function.update_self] at hl
    change word (U₁) p v.val.deck = word (U₁) p ((Q 1).generator ((L₁) (β i))) at hv
    rw [out_label, outTag, dite_eq_left rfl] at hv
    have hq := outer_labels L i J g x u (j 1) (Q 1) h₁
    have hw' := through L _ (Q 1) (L₁) (j 1) P _ _ hq v _ hv (p + 1) le_rfl _
      (h₁.2.1 (edge g i J 1))
    exact excludes L i hs E _ hw _ ρ y hl.le ((hy' _).trans hw') hbad
  rw [Function.update_of_ne h] at hl
  exact (not_lt.mpr hr') hl

end WP.V5.GenuineChildCut.CuspOuter
end

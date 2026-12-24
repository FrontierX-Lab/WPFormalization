import Papers.WP.Proof.Tight.JointCuspTrio
import Papers.WP.Proof.Tight.JointCuspDescent
import Papers.WP.Proof.Tight.JointCuspParent

/-! The seam and the entire inner component cannot support a shorter competitor. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspInner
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

open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

variable {p k : ℕ} {R S : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))} (L : Fin p → ℝ) (i : Fin p)
  (J : Finset (Fin k))

local notation "A₀" => Fin.append L (fun _ : Fin (k + 1) => (0 : ℝ))
local notation "a₀" j:max => Fin.castAdd (k + 1) j
local notation "b₀" j:max => Fin.natAdd p (Fin.succ j)

open CuspDescent CuspParent CuspPartition WP.V5.CutComponentFamily

variable {g : ℕ}

def Wall (P : PeripheralSystem R.val (p + (k + 1))) (u : PSLAxis R.val) : Prop :=
  word P p u.deck = word P p (P.generator (a₀ i)) ∧
    word P (p + 1) u.deck ≠ word P (p + 1) (P.generator (a₀ i))

set_option maxHeartbeats 1300000 in
-- Match the canonical cut diagram before projecting the two filled words.
lemma wall (hs : Stable g p) (E : ReferencePants R P g)
    (j : Fin 1 ↪ Fin (pantsDimension g (p + (k + 1)))) (hJ : CuspBounds.Labelled i J E j) :
    Wall i P (E.axis (j 0)) := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨e⟩ := hJ
  have h := CuspType.of_isomorphism i J e
  exact (CuspCriterion.new_iff l P E p (a₀ i) (Fin.natAdd p 0)
    (by simp) (by simp) (E.axis ∘ j) (CuspAdapted.simple E j)
    (protected_nonzero hs P E i)).mpr h.1

lemma distinct (hs : Stable g p) (E : ReferencePants R P g) (j : Fin p)
    (h : word P p (P.generator (a₀ j)) = word P p (P.generator (a₀ i))) :
    j = i := by
  have hh := (CuspDefect.projection_eq_capped (p := p) (k := k + 1) P
    (boundary P (a₀ j)).val (boundary P (a₀ i)).val).mp h
  have he := distinct_protected P (actualWPPeripheral g p hs) E (actualWPPants g p hs) i _ hh
  have hval := congrArg Fin.val he
  exact Fin.ext hval

lemma witness (t : ℝ) (ρ : MarkedRepresentation P (A₀)) (y : ActualSimpleOriginalCurve R.val)
    (h : Violation L i t ρ y) :
    ∃ j : Fin p, word P p y.val.deck = word P p (P.generator (a₀ j)) ∧ len ρ y ≤ L j := by
  rcases h with ⟨j, hj, hl, _⟩ | ⟨he, hl⟩
  · exact ⟨j, hj, hl⟩
  exact ⟨i, projection_mono P (Nat.le_succ p) (a := (cycle P y).val)
    (b := (boundary P (a₀ i)).val) he, hl⟩

lemma excludes (hs : Stable g p) (E : ReferencePants R P g) (u : PSLAxis R.val)
    (hu : Wall i P u) (t : ℝ) (ρ : MarkedRepresentation P (A₀))
    (y : ActualSimpleOriginalCurve R.val) (hy : t ≤ len ρ y)
    (he : word P (p + 1) y.val.deck = word P (p + 1) u.deck) :
    ¬ Violation L i t ρ y := by
  rintro (⟨j, hj, _, hj'⟩ | ⟨h, _⟩)
  · have ha : word P p y.val.deck = word P p u.deck :=
      projection_mono P (Nat.le_succ p) (a := (cycle P y).val)
        (b := referenceUnorientedWord u.deck) he
    exact (hj'.resolve_right (not_lt.mpr hy))
      (distinct i hs E j (hj.symm.trans (ha.trans hu.1)))
  exact hu.2 (he.symm.trans h)

lemma physical (ρ : MarkedRepresentation P (A₀)) (y : ActualSimpleOriginalCurve R.val)
    (a : Deck R.val) (h : pslConjugateOrInverse y.val.deck a) :
    len ρ y = physicalLength (ρ.val.hom a) := by
  unfold len
  obtain ⟨b, hb | hb⟩ := h
  · rw [hb, map_mul, map_mul, map_inv, physicalLength_conjugate]
  rw [hb, map_mul, map_mul, map_inv, map_inv, physicalLength_conjugate, physicalLength_inv]

lemma seam (hs : Stable g p) (E : ReferencePants R P g) (u : PSLAxis R.val)
    (hu : Wall i P u) (t : ℝ) (ρ : MarkedRepresentation P (A₀))
    (ht : t = physicalLength (ρ.val.hom u.deck))
    (y : ActualSimpleOriginalCurve R.val) (he : pslConjugateOrInverse y.val.deck u.deck) :
    ¬ Violation L i t ρ y :=
  excludes L i hs E u hu t ρ y (ht.trans (physical L ρ y _ he).symm).le
    (Quot.sound (Or.inl he))

variable (x : PositiveLengths 1) (u : Fin 1 → PSLAxis R.val)
  (j : Deck S.val →* Deck R.val)
local notation "D" => cut g i J
local notation "B₀" c:max => CuspKernel.lengths g i J L x c

set_option maxHeartbeats 1900000 in
-- Compare the three possible filled inner classes one by one, including the newly protected cusp.
theorem inside (hs : Stable g p) (E : ReferencePants R P g)
    (hu : Wall i P (u 0)) (Q : PeripheralSystem S.val ((D).boundaryCount 0))
    (T : ReferencePants S Q 0) (h : CuspTag.Side P u (D) 0 Q j)
    (ρ : MarkedRepresentation P (A₀)) (τ : MarkedRepresentation Q (B₀ 0))
    (hτ : τ.val = restrictMarkedHolonomy j ρ.val)
    (ht : Tight (inner g i J) τ)
    (y : ActualSimpleOriginalCurve R.val) (v : ActualSimpleOriginalCurve S.val)
    (hy : pslConjugateOrInverse y.val.deck (j v.val.deck)) :
    ¬ Violation L i (x.val 0) ρ y := by
  intro hbad
  obtain ⟨r, hr, hr'⟩ := witness L i _ ρ y hbad
  let e := inner g i J
  let U := CuspMask.rename Q e
  let l := classicalLift (Deck S.val) S.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck S.val) S.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck S.val) S.val.property.2
  let b := fun _ : Fin 1 => v.val
  have hb : IsSimpleCut S.val b :=
    ⟨fun _ => v.property, fun d d' hd => (hd (Subsingleton.elim d d')).elim⟩
  have hq := inner_labels L i J g x u j Q h
  have hy' (m) : word P m y.val.deck = word P m (j v.val.deck) := Quot.sound (Or.inl hy)
  have hne : word P p (j v.val.deck) ≠ word P p 1 :=
    fun hh => protected_nonzero hs P E r (hr.symm.trans ((hy' p).trans hh))
  have hlen : len ρ y = len τ v := by
    rw [physical L ρ y _ hy, len, hτ]
    rfl
  have hc := CuspTrio.classify l U (reindexReferencePants Q e T) b hb
  rcases hc with hv | ⟨d, hv⟩
  · apply hne
    have hf (d : Fin (3 + J.card)) (hd : 3 ≤ d.val) :
        word P p (j (U.generator d)) = word P p 1 := by
      induction d using Fin.addCases with
      | left d => simp at hd; omega
      | right d =>
        obtain ⟨s, hs⟩ := hq.1 d
        have hh : word P p (j (U.generator (Fin.natAdd 3 d))) =
            word P p (P.generator (b₀ s)) :=
          Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hs))
        exact hh.trans ((word_one _ _ _).mpr
          (Subgroup.subset_normalClosure ⟨b₀ s, by simp, rfl⟩))
    have he : word P p (j v.val.deck) = word P p (j 1) :=
      CuspTransfer.descend j 3 p hf (a := referenceUnorientedWord v.val.deck)
        (b := referenceUnorientedWord 1) hv
    rwa [map_one] at he
  have hl := ht d v hv
  have hl' : (B₀ 0) (e (Fin.castAdd J.card d)) =
      CuspGluing.sphere (L i) (x.val 0) d := by
    simpa only [CuspKernel.lengths, comp_apply, Fin.append_left] using
      congrFun (inner_lengths g i J L x.val) (Fin.castAdd J.card d)
  change (B₀ 0) (e (Fin.castAdd J.card d)) < _ at hl
  rw [hl', ← hlen] at hl
  have ho : e (Fin.castAdd J.card d) =
      Fintype.equivFin ((D).Boundary 0) (inTag g i J (.inl d)) := by
    unfold e
    rw [CuspShore.inner, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd]
    rfl
  change word U 3 v.val.deck = word U 3 (Q.generator (e (Fin.castAdd J.card d))) at hv
  rw [ho] at hv
  fin_cases d
  · have he := through L _ Q e j P _ _ hq v _ hv p (Nat.le_succ p) _
      (h.1 ⟨a₀ i, by simp⟩)
    have hir := distinct i hs E r (hr.symm.trans ((hy' p).trans he))
    subst r
    exact (not_lt.mpr hr') hl
  · have he := through L _ Q e j P _ _ hq v _ hv (p + 1) le_rfl _
      (h.2.1 (edge g i J 0))
    exact excludes L i hs E _ hu _ ρ y (le_of_lt hl) ((hy' _).trans he) hbad
  have he := through L _ Q e j P _ _ hq v _ hv p (Nat.le_succ p) _
    (h.1 ⟨Fin.natAdd p 0, distinguished g i J⟩)
  exact hne (he.trans ((word_one _ _ _).mpr
    (Subgroup.subset_normalClosure ⟨Fin.natAdd p 0, by simp, rfl⟩)))

end WP.V5.GenuineChildCut.CuspInner
end

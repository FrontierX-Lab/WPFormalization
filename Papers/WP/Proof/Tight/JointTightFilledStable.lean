import Papers.WP.Proof.Tight.JointTightSeparation

/-! Stability after filling only the unprotected cusps. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightFilledStable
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
open Protected CuspDefect

open WP.V5.Local.Statements PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest


open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.CutComponentFamily

variable {p n k : ℕ} {R S : CofiniteSurfaceGroup} {P : PeripheralSystem R.val (p + n)}
    (D : MulticurveCutData (p + n) k)

/-- Only the last n labelled cusps are filled. -/
def fill : MulticurveCutData p k :=
  ⟨D.components, D.genus, fun i => D.cuspVertex (i.castAdd n), D.edgeVertex⟩

variable (c : Fin D.components)

abbrev Removed := {i : Fin n // D.cuspVertex (i.natAdd p) = c}

def includeBoundary : (fill D).Boundary c → D.Boundary c
  | .inl b => .inl ⟨b.val.castAdd n, b.property⟩
  | .inr e => .inr e

def join : (fill D).Boundary c ⊕ Removed D c → D.Boundary c
  | .inl b => includeBoundary D c b
  | .inr i => .inl ⟨i.val.natAdd p, i.property⟩

lemma join_bijective : Bijective (join D c) := by
  constructor
  · rintro ((b | e) | i) ((d | f) | j) h
    · have he : b.val.castAdd n = d.val.castAdd n :=
        congrArg Subtype.val (Sum.inl.inj h)
      have hn := congrArg (fun z : Fin (p + n) => z.val) he
      exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext (Fin.ext hn)))
    · cases h
    · have he : b.val.castAdd n = j.val.natAdd p :=
        congrArg Subtype.val (Sum.inl.inj h)
      have hn : b.val.val = p + j.val.val := congrArg Fin.val he
      omega
    · cases h
    · exact congrArg Sum.inl (congrArg Sum.inr (Sum.inr.inj h))
    · cases h
    · have he : i.val.natAdd p = d.val.castAdd n :=
        congrArg Subtype.val (Sum.inl.inj h)
      have hn : p + i.val.val = d.val.val := congrArg Fin.val he
      omega
    · cases h
    · have he : i.val.natAdd p = j.val.natAdd p :=
        congrArg Subtype.val (Sum.inl.inj h)
      have hn : p + i.val.val = p + j.val.val := congrArg Fin.val he
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (Nat.add_left_cancel hn)))
  · rintro (⟨i, hi⟩ | e)
    · induction i using Fin.addCases with
      | left b => exact ⟨.inl (.inl ⟨b, hi⟩), rfl⟩
      | right i => exact ⟨.inr ⟨i, hi⟩, rfl⟩
    exact ⟨.inl (.inr e), rfl⟩

/-- Relabel the child with all retained boundaries first, including the
    protected labels of the ambient surface. -/
def reorder : Fin ((fill D).boundaryCount c + Fintype.card (Removed D c)) ≃
    Fin (D.boundaryCount c) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Fintype.equivFin ((fill D).Boundary c)).symm
      (Fintype.equivFin (Removed D c)).symm).trans
        ((Equiv.ofBijective (join D c) (join_bijective D c)).trans
          (Fintype.equivFin (D.Boundary c))))

lemma reorder_first (d : Fin ((fill D).boundaryCount c)) :
    reorder D c (d.castAdd (Fintype.card (Removed D c))) =
      Fintype.equivFin (D.Boundary c) (includeBoundary D c
        ((Fintype.equivFin ((fill D).Boundary c)).symm d)) := by
  rw [reorder, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma reorder_last (d : Fin (Fintype.card (Removed D c))) :
    reorder D c (d.natAdd ((fill D).boundaryCount c)) =
      Fintype.equivFin (D.Boundary c) (join D c
        (.inr ((Fintype.equivFin (Removed D c)).symm d))) := by
  rw [reorder, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

variable (u : Fin k → PSLAxis R.val) (Q : PeripheralSystem S.val (D.boundaryCount c))
    (j : Deck S.val →* Deck R.val) (h : CuspTag.Side P u D c Q j)

def ambient (P : PeripheralSystem R.val (p + n)) : (fill D).Boundary c → Deck R.val
  | .inl b => P.generator (b.val.castAdd n)
  | .inr e => (u e.val.1).deck

include h in
lemma side (d : Fin ((fill D).boundaryCount c)) :
    word P p (ambient D c u P ((Fintype.equivFin ((fill D).Boundary c)).symm d)) =
      word P p (j ((CuspMask.rename Q (reorder D c)).generator
        (d.castAdd (Fintype.card (Removed D c))))) := by
  change _ = word P p (j (Q.generator (reorder D c _)))
  rw [reorder_first]
  cases (Fintype.equivFin ((fill D).Boundary c)).symm d with
  | inl b => exact Quot.sound (Or.inl (h.1 ⟨b.val.castAdd n, b.property⟩))
  | inr e => exact Quot.sound (Or.inl (h.2.1 e))

include h in
lemma free (d : Fin ((fill D).boundaryCount c + Fintype.card (Removed D c)))
    (hd : (fill D).boundaryCount c ≤ d.val) :
    word P p (j ((CuspMask.rename Q (reorder D c)).generator d)) = word P p 1 := by
  induction d using Fin.addCases with
  | left d => simp at hd; omega
  | right d =>
    let i := (Fintype.equivFin (Removed D c)).symm d
    let s : Cusp D c := ⟨i.val.natAdd p, i.property⟩
    change word P p (j (Q.generator (reorder D c (d.natAdd ((fill D).boundaryCount c))))) = _
    rw [reorder_last]
    have hh : word P p (j (Q.generator (Fintype.equivFin (D.Boundary c) (.inl s)))) =
        word P p (P.generator s.val) :=
      Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm (h.1 s)))
    refine hh.trans ((word_one _ _ _).mpr (Subgroup.subset_normalClosure ?_))
    exact ⟨s.val, Nat.le_add_right _ _, rfl⟩

include h in
lemma descend (a b : Deck S.val) (he :
    word (CuspMask.rename Q (reorder D c)) ((fill D).boundaryCount c) a =
      word (CuspMask.rename Q (reorder D c)) ((fill D).boundaryCount c) b) :
    word P p (j a) = word P p (j b) :=
  CuspTransfer.descend j ((fill D).boundaryCount c) p (free D c u Q j h)
    (a := referenceUnorientedWord a) (b := referenceUnorientedWord b) he

include h in
theorem sphere (hc : D.ConnectedWithin Finset.univ) (hq : 2 ≤ D.components)
    (E : ReferencePants S Q 0) (hn : ∀ i, word P p (u i).deck ≠ word P p 1)
    (hi : Injective (fun i => word P p (u i).deck))
    (hproper : ∀ i (b : Fin p), word P p (u i).deck ≠ word P p (P.generator (b.castAdd n))) :
    3 ≤ (fill D).boundaryCount c := by
  by_contra! hm
  obtain ⟨s, hs⟩ := TightStable.outbound D c hc hq
  let e := Fintype.equivFin ((fill D).Boundary c)
  let d : Fin ((fill D).boundaryCount c) := e (.inr s)
  let T := CuspMask.rename Q (reorder D c)
  have hd : e.symm d = .inr s := e.symm_apply_apply _
  have hside := side D c u Q j h d
  rw [show (Fintype.equivFin ((fill D).Boundary c)).symm d = .inr s from hd] at hside
  have ha : word T ((fill D).boundaryCount c)
        (T.generator (d.castAdd (Fintype.card (Removed D c)))) ≠
      word T ((fill D).boundaryCount c) 1 := by
    intro hw
    have ht := descend D c u Q j h _ _ hw
    rw [map_one] at ht
    exact hn s.val.1 (hside.trans ht)
  obtain ⟨b, hb, he⟩ := TightAnnulus.collapse T (reindexReferencePants Q (reorder D c) E)
    d (by omega) ha
  have hf := hside.trans ((descend D c u Q j h _ _ he).trans (side D c u Q j h b).symm)
  change word P p (u s.val.1).deck = word P p (ambient D c u P (e.symm b)) at hf
  cases eq : e.symm b with
  | inl z =>
    rw [eq] at hf
    exact hproper _ z.val hf
  | inr z =>
    rw [eq] at hf
    have ht : s = z := hs z (hi hf)
    exact hb (e.symm.injective (eq.trans (ht ▸ hd.symm)))

include h in
theorem stable (hc : D.ConnectedWithin Finset.univ) (hq : 2 ≤ D.components)
    (E : ReferencePants S Q (D.genus c)) (hn : ∀ i, word P p (u i).deck ≠ word P p 1)
    (hi : Injective (fun i => word P p (u i).deck))
    (hproper : ∀ i (b : Fin p), word P p (u i).deck ≠ word P p (P.generator (b.castAdd n))) :
    Stable (D.genus c) ((fill D).boundaryCount c) := by
  unfold Stable
  by_cases hz : D.genus c = 0
  · rw [hz] at E
    have ht := sphere D c u Q j h hc hq E hn hi hproper
    omega
  obtain ⟨s, _⟩ := TightStable.outbound D c hc hq
  have d : Fin ((fill D).boundaryCount c) :=
    Fintype.equivFin ((fill D).Boundary c) (.inr s)
  have := d.isLt
  omega

end WP.V5.GenuineChildCut.TightFilledStable

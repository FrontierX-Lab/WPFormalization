import Papers.WP.Proof.Tight.JointTightAssignedParent
import Papers.WP.Proof.Tight.JointTightAssignedMass

/-! A parent satisfying both tightness conditions gives the required
strict inequalities on each assigned child. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedForward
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
open WP.V5.CutComponentFamily
open TightAssigned TightAssignedMass TightAssignedParent

variable {R S : CofiniteSurfaceGroup} {n m g p k : ℕ}

section Boundary

variable {P : PeripheralSystem R.val m} {A : Fin m → ℝ}

theorem criterion (hs : Stable g p) (D : ReferencePants R P g)
    (e : Fin (p + n) ≃ Fin m) (ρ : MarkedRepresentation P A) :
    TightCutKernel.test e p (toMarkedClass ρ) ↔ Tight e ρ := by
  constructor
  · intro h i x he
    by_contra! hn
    have hc := h (Fin.castAdd n i) i.isLt (cycle P x) he ((length_eq ρ x).le.trans hn)
    exact internal P x ⟨_, hc.symm⟩
  intro h j
  induction j using Fin.addCases with
  | right j => intro hj; simp at hj
  | left i =>
    intro _ c he hl
    by_cases hc : ∃ u, boundary P u = c
    · obtain ⟨u, rfl⟩ := hc
      let U := CuspMask.rename P e
      have he' : CuspDefect.projection U p (boundary U (e.symm u)).val =
          CuspDefect.projection U p (boundary U (Fin.castAdd n i)).val := by
        change CuspDefect.projection U p (boundary P (e (e.symm u))).val = _
        rw [e.apply_symm_apply]
        exact he
      have hi := distinct_protected U (actualWPPeripheral g p hs)
        (reindexReferencePants P e D) (actualWPPants g p hs) i (e.symm u)
        ((CuspDefect.projection_eq_capped U _ _).mp he')
      rw [← hi, e.apply_symm_apply]
    obtain ⟨x, rfl⟩ := represent c hc
    rw [length_eq] at hl
    exact ((h i x he).not_ge hl).elim

end Boundary

variable {P : PeripheralSystem R.val (p + n)} (D : MulticurveCutData p k)
    (a : Fin n → Fin D.components) (u : Fin k → PSLAxis R.val) (c : Fin D.components)
    (Q : PeripheralSystem S.val ((extend D a).boundaryCount c)) (j : Deck S.val →* Deck R.val)
    (h : CuspTag.Side P u (extend D a) c Q j)

include h in
lemma free (d : Fin (D.boundaryCount c + D.assignedCount a c))
    (hd : D.boundaryCount c ≤ d.val) :
    word P p (j ((CuspMask.rename Q (order D a c)).generator d)) = word P p 1 := by
  induction d using Fin.addCases with
  | left d => simp at hd; omega
  | right d =>
    let i := (Fintype.equivFin (Added D a c)).symm d
    let s : {z : Fin (p + n) // (extend D a).cuspVertex z = c} :=
      ⟨i.val.natAdd p, by simpa [TightAssigned.extend] using i.property⟩
    change word P p (j (Q.generator (order D a c (d.natAdd (D.boundaryCount c))))) = _
    rw [order_last]
    have hh : word P p (j (Q.generator (Fintype.equivFin ((extend D a).Boundary c) (.inl s)))) =
        word P p (P.generator s.val) :=
      Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm (h.1 s)))
    refine hh.trans ((word_one _ _ _).mpr (Subgroup.subset_normalClosure ?_))
    exact ⟨s.val, Nat.le_add_right _ _, rfl⟩

variable {L : Fin p → ℝ} {K : Fin n → ℝ} (x : PositiveLengths k)
    (ρ : MarkedRepresentation P (Fin.append L K))

theorem strict (hw : accepts u (toMarkedClass ρ))
    (hx : ∀ i, physicalLength (ρ.val.hom (u i).deck) = x.val i)
    (i : Fin k) (y : ActualSimpleOriginalCurve R.val)
    (hd : Disjoint (pslAxisTrace R.val (u i)) (pslAxisTrace R.val y.val))
    (he : word P p y.val.deck = word P p (u i).deck) :
    x.val i < len ρ y := by
  by_contra! hn
  have ht := (hw.2.2 i).2 (referenceUnorientedWord y.val.deck)
    ((CuspDefect.projection_eq_capped P _ _).mp he)
    (by rw [TightWords.physical]; exact positive ρ y)
    (by rw [TightWords.physical, TightWords.physical, hx]; exact hn)
  have heq : pslConjugateOrInverse y.val.deck (u i).deck :=
    pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact ht)
  rw [← pslAxisTrace_eq_of_conjugateOrInverse y.val (u i) heq] at hd
  exact Set.disjoint_left.mp hd
    (show _ ∈ pslAxisTrace R.val (u i) from ⟨_, ⟨0, rfl⟩, rfl⟩) ⟨_, ⟨0, rfl⟩, rfl⟩

include h in
theorem child (hw : accepts u (toMarkedClass ρ))
    (hx : ∀ i, physicalLength (ρ.val.hom (u i).deck) = x.val i)
    (τ : MarkedRepresentation Q (inherited D a L K x c))
    (hτ : τ.val = restrictMarkedHolonomy j ρ.val) :
    Tight (order D a c) τ := by
  intro d v hv
  obtain ⟨y, hy, hd⟩ := h.2.2 v
  have hlen : len ρ y = len τ v := by
    unfold len
    rw [hy, hτ]
    rfl
  let w := order D a c (d.castAdd (D.assignedCount a c))
  have through : word P p (j v.val.deck) = word P p (j (Q.generator w)) :=
    CuspTransfer.descend j (D.boundaryCount c) p (free D a u c Q j h)
      (a := referenceUnorientedWord v.val.deck) (b := referenceUnorientedWord (Q.generator w)) hv
  rw [← hlen]
  change inherited D a L K x c w < _
  unfold w at through ⊢
  rw [order_first] at through ⊢
  rw [TightAssignedMass.inherited, inheritedCutLengths, Equiv.symm_apply_apply]
  generalize (Fintype.equivFin (D.Boundary c)).symm d = b at through ⊢
  cases b with
  | inl b =>
    let s : {z : Fin (p + n) // (extend D a).cuspVertex z = c} :=
      ⟨b.val.castAdd n, by simpa [TightAssigned.extend] using b.property⟩
    have hz : word P p y.val.deck = word P p (P.generator s.val) := by
      rw [hy]
      exact through.trans (Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm (h.1 s))))
    change Fin.append L K s.val < _
    by_contra! hn
    have hc := hw.1 s.val b.val.isLt (cycle P y) hz ((length_eq ρ y).le.trans hn)
    exact internal P y ⟨_, hc.symm⟩
  | inr e =>
    change x.val e.val.1 < _
    apply strict u x ρ hw hx _ y (hd _)
    rw [hy]
    exact through.trans (Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm (h.2.1 e))))

include h in
theorem test (hw : accepts u (toMarkedClass ρ))
    (hx : ∀ i, physicalLength (ρ.val.hom (u i).deck) = x.val i)
    (τ : MarkedRepresentation Q (inherited D a L K x c))
    (hτ : τ.val = restrictMarkedHolonomy j ρ.val)
    (hs : Stable (D.genus c) (D.boundaryCount c)) (E : ReferencePants S Q (D.genus c)) :
    TightCutKernel.test (order D a c) (D.boundaryCount c) (toMarkedClass τ) :=
  (criterion hs E _ τ).mpr (child D a u c Q j h x ρ hw hx τ hτ)

end WP.V5.GenuineChildCut.TightAssignedForward
end

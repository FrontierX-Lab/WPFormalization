import Papers.WP.Proof.Tight.JointTightChildPieces

/-! A disjoint competitor strictly beats or ties a cut in the parent
whenever tightness fails on one of its children. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightParent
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
variable {n k : ℕ} {R S : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}

def Wins (P : PeripheralSystem R.val n) (u : Fin k → PSLAxis R.val)
    (x : Fin k → ℝ) (p : MarkedClass P (fun _ => 0)) : Prop :=
  ∀ i, ∀ c : Cycle P, (¬ ∃ j, boundary P j = c) →
    c.val ≠ referenceUnorientedWord (u i).deck →
    CuspDefect.projection P 0 c.val = word P 0 (u i).deck → x i < cycleLength p c

theorem measurable (P : PeripheralSystem R.val n) (u : Fin k → PSLAxis R.val)
    (x : MarkedClass P (fun _ => 0) → Fin k → ℝ) (hx : Measurable x) :
    MeasurableSet {p | Wins P u (x p) p} := by
  classical
  unfold Wins
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun c => ?_
  by_cases hc : ∃ j, boundary P j = c
  · simp [hc]
  by_cases he : c.val = referenceUnorientedWord (u i).deck
  · simp [he]
  by_cases hm : CuspDefect.projection P 0 c.val = word P 0 (u i).deck
  · simp only [hc, he, hm, not_false_eq_true, true_implies, ne_eq]
    exact measurableSet_lt ((measurable_pi_apply i).comp hx) (measurable_cycleLength c)
  · simp [hm]

theorem strict (u : Fin k → PSLAxis R.val) (x : Fin k → ℝ)
    (ρ : MarkedRepresentation P (fun _ => 0)) (h : Wins P u x (toMarkedClass ρ))
    (i : Fin k) (y : ActualSimpleOriginalCurve R.val)
    (hd : Disjoint (pslAxisTrace R.val (u i)) (pslAxisTrace R.val y.val))
    (he : word P 0 y.val.deck = word P 0 (u i).deck) :
    x i < len ρ y := by
  rw [← CuspAxisTest.length_eq]
  refine h i _ (internal P y) ?_ he
  intro eq
  have heq : pslConjugateOrInverse y.val.deck (u i).deck :=
    pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact eq)
  rw [← pslAxisTrace_eq_of_conjugateOrInverse y.val (u i) heq] at hd
  exact Set.disjoint_left.mp hd
    (show _ ∈ pslAxisTrace R.val (u i) from ⟨_, ⟨0, rfl⟩, rfl⟩) ⟨_, ⟨0, rfl⟩, rfl⟩

variable (D : MulticurveCutData n k) (u : Fin k → PSLAxis R.val) (c : Fin D.components)
    (Q : PeripheralSystem S.val (D.boundaryCount c)) (j : Deck S.val →* Deck R.val)
    (h : CuspTag.Side P u D c Q j)

include h in
lemma free (d : Fin (degree D c + cuspCount D c)) (hd : degree D c ≤ d.val) :
    word P 0 (j ((CuspMask.rename Q (order D c)).generator d)) = word P 0 1 := by
  induction d using Fin.addCases with
  | left d => simp at hd; omega
  | right d =>
    let s := (Fintype.equivFin (Cusp D c)).symm d
    change word P 0 (j (Q.generator (order D c (Fin.natAdd (degree D c) d)))) = _
    rw [cusp]
    have hh : word P 0 (j (Q.generator (Fintype.equivFin (D.Boundary c) (.inl s)))) =
        word P 0 (P.generator s.val) :=
      Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm (h.1 s)))
    refine hh.trans ((word_one _ _ _).mpr (Subgroup.subset_normalClosure ?_))
    exact ⟨s.val, Nat.zero_le _, rfl⟩

include h in
theorem child (x : PositiveLengths k) (ρ : MarkedRepresentation P (fun _ => 0))
    (hw : Wins P u x.val (toMarkedClass ρ))
    (τ : MarkedRepresentation Q (TightChildPieces.inherited D x c))
    (hτ : τ.val = restrictMarkedHolonomy j ρ.val) :
    Tight (order D c) τ := by
  intro d v hv
  obtain ⟨y, hy, hd⟩ := h.2.2 v
  have hlen : len ρ y = len τ v := by
    unfold len
    rw [hy, hτ]
    rfl
  let s := (Fintype.equivFin (Edge D c)).symm d
  let w := order D c (Fin.castAdd (cuspCount D c) d)
  have hz : pslConjugateOrInverse (u s.val.1).deck (j (Q.generator w)) := by
    unfold w
    rw [edge]
    exact h.2.1 s
  have through : word P 0 (j v.val.deck) = word P 0 (j (Q.generator w)) :=
    CuspTransfer.descend j (degree D c) 0 (free D u c Q j h)
      (a := referenceUnorientedWord v.val.deck) (b := referenceUnorientedWord (Q.generator w)) hv
  have hside : TightChildPieces.inherited D x c w = x.val s.val.1 := by
    unfold TightChildPieces.inherited w
    rw [edge, inheritedCutLengths, Equiv.symm_apply_apply]
    rfl
  rw [← hlen, hside]
  apply strict u x.val ρ hw _ y (hd _)
  rw [hy]
  exact through.trans (Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hz)))

include h in
theorem test (x : PositiveLengths k) (ρ : MarkedRepresentation P (fun _ => 0))
    (hw : Wins P u x.val (toMarkedClass ρ))
    (τ : MarkedRepresentation Q (TightChildPieces.inherited D x c))
    (hτ : τ.val = restrictMarkedHolonomy j ρ.val)
    (hs : Stable (D.genus c) (degree D c)) (E : ReferencePants S Q (D.genus c)) :
    CuspMask.test (order D c) (degree D c) (toMarkedClass τ) := by
  refine sufficient hs E _ τ ?_ (child D u c Q j h x ρ hw τ hτ)
  intro i
  rw [cusp, TightChildPieces.inherited, inheritedCutLengths, Equiv.symm_apply_apply]
  rfl

section Invariance

variable {g : ℕ} {E : ReferencePants R P g}
    (C : MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (kept : Fin k ↪ Fin (pantsDimension g n))

local notation "X" => MarkedClass P (fun _ => 0)
local notation "axis" => E.axis ∘ kept

def radii (p : X) : Fin k → ℝ := fun i => (C.chart p).val.1 (kept i)

def weight (L : ℝ) : X → ℝ≥0∞ :=
  {p : X | Wins P (axis) (radii C kept p) p}.indicator
    (fun p => cutLengthTest k L (radii C kept p))

theorem measurable_weight (L : ℝ) : Measurable (weight C kept L) := by
  have hm : Measurable (radii C kept) := measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (kept i)).comp
      (measurable_fst.comp (measurable_subtype_coe.comp C.chart.measurable))
  exact ((cutLengthTest_measurable k L).comp hm).indicator (measurable P (axis) _ hm)

theorem marking (u : Fin k → PSLAxis R.val) (hs : IsSimpleCut R.val u)
    (a : PeripheralRelabelling P 1) (ha : ∀ i, pslConjugateOrInverse (u i).deck (a.deck (u i).deck))
    (x : Fin k → ℝ) (ρ : MarkedRepresentation P (fun _ => 0)) :
    Wins P u x (toMarkedClass (a.move P _ ρ)) ↔ Wins P u x (toMarkedClass ρ) := by
  let b (i : Fin k) := cycle P ⟨u i, hs.1 i⟩
  have hb (i) : CuspTransfer.move a (b i) = b i := by
    apply Subtype.ext
    exact Quot.sound (pslConjugateOrInverse_equivalence.symm (ha i))
  have he (i) (c : Cycle P) : CuspDefect.projection P 0 c.val = word P 0 (u i).deck ↔
      CuspDefect.projection P 0 (CuspTransfer.move a c).val = word P 0 (u i).deck := by
    have h' := CuspMask.cap a (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) 0 c (b i)
    rw [hb] at h'
    exact h'
  constructor
  · intro hw i c hc hne hcap
    let d := CuspTransfer.move (a.symm P) c
    have hback : CuspTransfer.move a d = c := CuspTransfer.back (a.symm P) c
    have hn : d.val ≠ referenceUnorientedWord (u i).deck := by
      intro eq
      exact hne (congrArg Subtype.val (hback.symm.trans
        ((congrArg (CuspTransfer.move a) (show d = b i from Subtype.ext eq)).trans (hb i))))
    have ht := hw i d (CuspTransfer.interior (a.symm P) c hc) hn
      ((he i d).mpr (by rwa [hback]))
    rwa [CuspTransfer.length, hback] at ht
  intro hw i c hc hne hcap
  rw [CuspTransfer.length]
  refine hw i _ (CuspTransfer.interior a c hc) ?_ ((he i c).mp hcap)
  intro eq
  have eq' : CuspTransfer.move a c = CuspTransfer.move a (b i) := by
    rw [hb]
    exact Subtype.ext eq
  have e' := congrArg (CuspTransfer.move (a.symm P)) eq'
  rw [CuspTransfer.back, CuspTransfer.back] at e'
  exact hne (congrArg Subtype.val e')

variable {M : GeometricMarkingGroup P} (B : InversePrecompositionAction P (fun _ => 0) M)

include B in
theorem invariant (L : ℝ) (r : referenceOrderedTupleStabilizer M
    (fun i => (E.axis (kept i)).deck)) (p : X) :
    weight C kept L (BorderedWP.move P _ B r.val p) = weight C kept L p := by
  let _ := M.inner_normal
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective r.val⁻¹
  have hm : mappingClassOf P M f = r.val⁻¹ := hf
  have hi : mappingClassOf P M f⁻¹ = r.val := by rw [map_inv, hm, inv_inv]
  have hs := (markingClassOf_mem_referenceOrderedTupleStabilizer M
    (fun i => (E.axis (kept i)).deck) f).mp
    (hm.symm ▸ (referenceOrderedTupleStabilizer M
      (fun i => (E.axis (kept i)).deck)).inv_mem r.property)
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep p
  have hx : toMarkedClass ρ = p := hρ
  have hl : radii C kept (BorderedWP.move P _ B r.val p) = radii C kept p := by
    funext i
    rw [← hi, ← hx, BorderedWP.move, B.on_representatives, radii, radii,
      C.actualLength, C.actualLength]
    exact markedPhysicalLength_eq_of_signed_conjugate ρ.val (hs i)
  have ha := (M.geometric_mem f.val).mp f.property
  obtain ⟨F, hF, hE⟩ := ha.2
  let a : PeripheralRelabelling P 1 :=
    { deck := f.val
      peripheral := fun i => by
        obtain ⟨b, hb⟩ := ha.1 i
        exact ⟨b, Or.inl hb⟩
      lift := F
      lift_isotopy := hF
      lift_equivariant := hE }
  have hu : IsSimpleCut R.val (axis) :=
    ⟨fun i => E.simple (kept i), fun i j h =>
      E.disjoint (kept i) (kept j) (kept.injective.ne h)⟩
  have hw : Wins P (axis) (radii C kept p) (BorderedWP.move P _ B r.val p) ↔
      Wins P (axis) (radii C kept p) p := by
    rw [← hi, ← hx, BorderedWP.move, B.on_representatives]
    exact marking (axis) hu a hs _ ρ
  let U := {q | Wins P (axis) (radii C kept q) q}
  have hm : BorderedWP.move P _ B r.val p ∈ U ↔ p ∈ U := by
    change Wins P (axis) (radii C kept (BorderedWP.move P _ B r.val p)) _ ↔ _
    rw [hl]
    exact hw
  by_cases h : p ∈ U
  · rw [weight, indicator_of_mem (hm.mpr h), indicator_of_mem h, hl]
  · rw [weight, indicator_of_notMem (mt hm.mp h), indicator_of_notMem h]

end Invariance
end WP.V5.GenuineChildCut.TightParent
end

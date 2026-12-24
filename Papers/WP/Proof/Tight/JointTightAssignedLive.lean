import Papers.WP.Proof.Tight.JointTightAssignedPrune
import Papers.WP.Proof.Tight.JointTightAssigned
import Papers.WP.Proof.Tight.JointCuspOuter

/-! On a stable filled chamber, all retained peripheral classes can be
kept nontrivial in a single dihedral quotient, even if one selected
retained peripheral class is required to vanish. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedInk
open Set Function MulAction
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open PantsHolonomy WP.V5.Local.Statements WP.V5.Local.BasedCarrier
open WP.External PantsVertex PantsPruning PrunedWeights Protected

variable {R : CofiniteSurfaceGroup} {p n g : ℕ}
  (P : PeripheralSystem R.val (p + n)) (D : ReferencePants R P g) (hs : Stable g p)

include D hs in
theorem survives (i : Fin p) :
    word P p (P.generator (i.castAdd n)) ≠ word P p 1 := by
  let Q := actualWPPeripheral g p hs
  obtain ⟨e,hf,hp⟩ := partial_filling_deck P Q D (actualWPPants g p hs)
  have hsub : Subgroup.normalClosure (CuspDefect.freeSet P p) ≤ e.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,hj,rfl⟩
    induction j using Fin.addCases with
    | left j => simp at hj; omega
    | right j => exact hf j
  intro h
  have hk : e (P.generator (i.castAdd n)) = 1 := hsub ((word_one P p _).mp h)
  have he := hp i
  rw [hk] at he
  have hc : pslConjugateOrInverse 1 (Q.generator i) :=
    pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact he)
  obtain ⟨x,hx|hx⟩ := hc
  · exact (Q.primitive i).1 (by simpa using hx)
  exact (Q.primitive i).1 (by simpa using hx)

include hs D in
theorem persists {k : ℕ} (A : MulticurveCutData (p + n) k)
    (f : Fin k → PSLAxis R.val) (ht : ∀ v, A.boundaryCount v = 3)
    (hw : ∀ i, Triangle A (cost P p i ∘ labels P f))
    (S : Fin (p + n) → Prop) (hS : ∀ i, p ≤ i.val → S i)
    (hu : ∀ i j : Fin p, S (i.castAdd n) → S (j.castAdd n) → i = j)
    (b : Fin (p + n)) (hb : closed A S (.inl b)) : S b := by
  classical
  by_contra h
  induction b using Fin.addCases with
  | right i => exact h (hS _ (by simp))
  | left j =>
    have hn := survives P D hs j
    have hz (i) : cost P p i (P.generator (j.castAdd n)) ≤
        ∑ a, if S a then cost P p i (P.generator a) else 0 :=
      TightAssignedPrune.bound A S ht _ (hw i) (j.castAdd n) h hb
    by_cases he : ∃ i : Fin p, S (i.castAdd n)
    · obtain ⟨i,hi⟩ := he
      have hd : word P p (P.generator (j.castAdd n)) ≠
          word P p (P.generator (i.castAdd n)) := by
        intro hh
        have hc := (CuspDefect.projection_eq_capped (p := p) (k := n) P
          (boundary P (j.castAdd n)).val (boundary P (i.castAdd n)).val).mp hh
        have hij := distinct_protected P (actualWPPeripheral g p hs) D
          (actualWPPants g p hs) i _ hc
        rw [hij] at h
        exact h hi
      have hz' := hz (i.castAdd n)
      rw [Finset.sum_eq_single (i.castAdd n)] at hz'
      · rw [ite_eq_left hi, cost, ite_eq_right hn, ite_eq_right hd, cost] at hz'
        have hi' := survives P D hs i
        simp only [ite_eq_right hi'] at hz'
        exact Nat.not_succ_le_self _ hz'
      · intro a _ hne
        split
        · rename_i ha
          induction a using Fin.addCases with
          | left a => exact (hne (congrArg (Fin.castAdd n) (hu a i ha hi))).elim
          | right a => exact PrunedWeights.free _ _ _ _ (by simp)
        rfl
      exact fun h => (h (Finset.mem_univ _)).elim
    have hzero (i : Fin (p + n)) (b : Fin (p + n)) :
        (if S b then cost P p i (P.generator b) else 0) = 0 := by
      split
      · rename_i h'
        induction b using Fin.addCases with
        | left b => exact (he ⟨b, h'⟩).elim
        | right b => exact PrunedWeights.free _ _ _ _ (by simp)
      rfl
    have hh := hz (j.castAdd n)
    simp only [hzero, Finset.sum_const_zero] at hh
    exact (PrunedWeights.positive P p _ hn).not_ge hh

set_option maxHeartbeats 1800000 in
-- All the native chamber representatives are taken in a single lifted chart.
include D hs in
theorem ink (S : Fin (p + n) → Prop) (hS : ∀ i, p ≤ i.val → S i)
    (hu : ∀ i j : Fin p, S (i.castAdd n) → S (j.castAdd n) → i = j) :
    ∃ φ : Deck R.val →* D3, ∀ i, IsConj (φ (P.generator i)) (code (S i)) := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let K := actualReferencePantsCut R l P D
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hg := actual_reference_geometricGenus R l hf P D
  have hT := actual_full_rank_native_cut_trivalent l.group K.classes K.injective K.simple
    K.disjoint hf β hg D.stable rfl
  let A := cutData l.group K.classes K.injective K.simple K.disjoint hf β
  let f := nativeReferencePSLAxis R.val l ∘ K.classes
  have ht := fun i => native R l K.classes K.injective K.simple K.disjoint hf P hT p i
  obtain ⟨φ, hφ⟩ := CuspPaint.paint R l K.classes K.injective K.simple K.disjoint hf P hT
    (closed A S) (valid A S)
  refine ⟨φ, fun i => ?_⟩
  have he : closed A S (.inl i) = S i :=
    propext ⟨persists P D hs A f (fun c => (hT c).2) ht S hS hu i, initial A S⟩
  rw [← he]
  exact hφ (.inl i)

end WP.V5.GenuineChildCut.TightAssignedInk
end

/-! A prescribed pair of peripheral labels can be the only two live
labels in a dihedral representation. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedPair
open Set Function MulAction
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open PantsHolonomy WP.V5.Local.Statements WP.V5.Local.BasedCarrier
open WP.V5.CutComponentFamily
open WP.External PantsVertex PantsPruning PrunedWeights Protected


variable {n g : ℕ} {R : CofiniteSurfaceGroup}

lemma three (P : PeripheralSystem R.val (3 + n)) (D : ReferencePants R P g)
    (i j : Fin (3 + n)) (h : i ≠ j) :
    ∃ φ : Deck R.val →* D3, ∀ v, IsConj (φ (P.generator v)) (code (v ≠ i ∧ v ≠ j)) := by
  let x := (0 : Fin 3).castAdd n
  let y := (1 : Fin 3).castAdd n
  let a := Equiv.swap x i
  let b := Equiv.swap (a y) j
  let e := a.trans b
  have hi : e x = i := by
    have hn : i ≠ a y := by
      have hh : a x ≠ a y := a.injective.ne (by simp [x, y])
      simpa [a] using hh
    rw [show e x = b (a x) from rfl, show a x = i from Equiv.swap_apply_left _ _]
    exact Equiv.swap_apply_of_ne_of_ne hn h
  have hj : e y = j := Equiv.swap_apply_left _ _
  let S (v : Fin (3 + n)) := e v ≠ i ∧ e v ≠ j
  have hb (v) (hv : S v) : v ≠ x ∧ v ≠ y :=
    ⟨fun he => hv.1 ((congrArg e he).trans hi), fun he => hv.2 ((congrArg e he).trans hj)⟩
  have hs (v : Fin (3 + n)) (hv : 3 ≤ v.val) : S v := by
    have hx : v ≠ x := fun h => by rw [h] at hv; simp [x] at hv
    have hy : v ≠ y := fun h => by rw [h] at hv; simp [y] at hv
    exact ⟨fun h => hx (e.injective (h.trans hi.symm)),
      fun h => hy (e.injective (h.trans hj.symm))⟩
  have hu (u v : Fin 3) (hu : S (u.castAdd n)) (hv : S (v.castAdd n)) : u = v := by
    have aux (z : Fin 3) (hz : S (z.castAdd n)) : z = 2 := by
      obtain ⟨h₁, h₂⟩ := hb _ hz
      fin_cases z
      · exact (h₁ rfl).elim
      · exact (h₂ rfl).elim
      rfl
    exact (aux u hu).trans (aux v hv).symm
  obtain ⟨φ,hφ⟩ := TightAssignedInk.ink (CuspMask.rename P e)
    (reindexReferencePants P e D) (by unfold WP.Stable; omega) S hs hu
  refine ⟨φ, fun v => ?_⟩
  have hn := hφ (e.symm v)
  change IsConj (φ (P.generator (e (e.symm v)))) (code (S (e.symm v))) at hn
  simpa only [S, e.apply_symm_apply] using hn

theorem pair (P : PeripheralSystem R.val n) (D : ReferencePants R P g)
    (i j : Fin n) (h : i ≠ j) :
    ∃ φ : Deck R.val →* D3, ∀ v, IsConj (φ (P.generator v)) (code (v ≠ i ∧ v ≠ j)) := by
  by_cases hn : 3 ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact three P D i j h
  have hm : n = 2 := by omega
  subst n
  exact TightAssignedInk.ink (p := 2) (n := 0) P D D.stable
    (fun v => v ≠ i ∧ v ≠ j) (fun _ h => False.elim (by omega)) (by
      intro u v hu hv
      exact False.elim (by omega))

end WP.V5.GenuineChildCut.TightAssignedPair
end

/-! Extending a prescribed boundary pattern from a filled chamber. The
boundary order includes both ends of a loop as separate protected flags. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedLive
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

open TightAssigned CuspCarry PantsHolonomy WP.V5.CutComponentFamily

variable {p n k : ℕ} {R : CofiniteSurfaceGroup}
    (D : MulticurveCutData p k) (a : Fin n → Fin D.components)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))

def pattern (b : Fin (p + n) → Prop) (d : Fin k → Prop) (c : Fin D.components) :
    (TightAssigned.extend D a).Boundary c → Prop
  | .inl i => b i.val
  | .inr e => d e.val.1

variable (b : Fin (p + n) → Prop) (d : Fin k → Prop)
    (hb : ∀ i, p ≤ i.val → b i)

def Sparse (c : Fin D.components) : Prop :=
  ∀ x y : D.Boundary c, pattern D a b d c (embed D a c x) →
    pattern D a b d c (embed D a c y) → x = y

set_option maxHeartbeats 900000 in
-- Compare the original, extended and retained flag orderings on this component.
include hb hs in
theorem ink (c : Fin D.components) {S : CofiniteSurfaceGroup}
    (Q : PeripheralSystem S.val ((TightAssigned.extend D a).boundaryCount c))
    (T : ReferencePants S Q (D.genus c)) (h : Sparse D a b d c) :
    ∃ φ : Deck S.val →* D3, ∀ i : (TightAssigned.extend D a).Boundary c,
      IsConj (φ (Q.generator (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) i)))
        (code (pattern D a b d c i)) := by
  let e := Fintype.equivFin ((TightAssigned.extend D a).Boundary c)
  let f := Fintype.equivFin (D.Boundary c)
  let U := CuspMask.rename Q (order D a c)
  let W := pattern D a b d c ∘ e.symm ∘ order D a c
  have hw (i) (hi : D.boundaryCount c ≤ i.val) : W i := by
    induction i using Fin.addCases with
    | left i => simp at hi; omega
    | right i =>
      unfold W e
      rw [comp_apply,comp_apply,order_last,Equiv.symm_apply_apply]
      exact hb (((Fintype.equivFin (Added D a c)).symm i).val.natAdd p) (by simp)
  have hu (i j : Fin (D.boundaryCount c)) (hi : W (i.castAdd (D.assignedCount a c)))
      (hj : W (j.castAdd (D.assignedCount a c))) :
      i = j := by
    unfold W e at hi hj
    rw [comp_apply,comp_apply,order_first,Equiv.symm_apply_apply] at hi hj
    exact f.symm.injective (h _ _ hi hj)
  obtain ⟨φ,hφ⟩ := TightAssignedInk.ink U (reindexReferencePants Q (order D a c) T)
    (hs c) W hw hu
  refine ⟨φ, fun i => ?_⟩
  have hh := hφ ((order D a c).symm (e i))
  change IsConj (φ (Q.generator (order D a c ((order D a c).symm (e i)))))
    (code (W ((order D a c).symm (e i)))) at hh
  simp only [W, comp_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hh
  exact hh

variable {P : PeripheralSystem R.val (p + n)} (u : Fin k → PSLAxis R.val)
    {S : Fin D.components → CofiniteSurfaceGroup}
    (Q : ∀ c, PeripheralSystem (S c).val ((TightAssigned.extend D a).boundaryCount c))
    (T : ∀ c, ReferencePants (S c) (Q c) (D.genus c))
    (j : ∀ c, Deck (S c).val →* Deck R.val)
    (hSide : ∀ c, CuspTag.Side P u (TightAssigned.extend D a) c (Q c) (j c))
    (he : Extend (TightAssigned.extend D a) S Q j)

include he hSide in
theorem glue
    (φ : ∀ c, Deck (S c).val →* D3)
    (hφ : ∀ c (i : (TightAssigned.extend D a).Boundary c),
      IsConj (φ c ((Q c).generator (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) i)))
        (code (pattern D a b d c i))) :
    ∃ F : Deck R.val →* D3,
      (∀ i, F (P.generator i) = 1 ↔ b i) ∧ (∀ i, F (u i).deck = 1 ↔ d i) ∧
      ∀ c x, F (j c x) = 1 ↔ φ c x = 1 := by
  obtain ⟨F,hF⟩ := he φ d (fun c s => hφ c (.inr s))
  have hh {x y : Deck R.val} (h : pslConjugateOrInverse x y) : F x = 1 ↔ F y = 1 :=
    ⟨PantsLeaf.conjugate F h, PantsLeaf.conjugate F (pslConjugateOrInverse_equivalence.symm h)⟩
  refine ⟨F, ?_, ?_, hF⟩
  · intro i
    let c := (TightAssigned.extend D a).cuspVertex i
    let s : {z // (TightAssigned.extend D a).cuspVertex z = c} := ⟨i,rfl⟩
    exact (hh ((hSide c).1 s)).trans ((hF c _).trans (CuspPaint.detects (hφ c (.inl s))))
  intro i
  let c := D.edgeVertex (i, 0)
  let s : {z // (TightAssigned.extend D a).edgeVertex z = c} := ⟨(i, 0),rfl⟩
  exact (hh ((hSide c).2.1 s)).trans ((hF c _).trans (CuspPaint.detects (hφ c (.inr s))))

include hs T he hSide in
theorem tint (z : Fin (p + n) → Prop) (hz : ∀ i, p ≤ i.val → z i)
    (hu : ∀ i j : Fin p, z (i.castAdd n) → z (j.castAdd n) → i = j) :
    ∃ F : Deck R.val →* D3, (∀ i, F (P.generator i) = 1 ↔ z i) ∧
      ∀ i, F (u i).deck ≠ 1 := by
  let B := fun _ : Fin k => False
  have hm (c) : Sparse D a z B c := by
    rintro (x|x) (y|y) hx hy
    · exact congrArg Sum.inl (Subtype.ext (hu x.val y.val hx hy))
    · exact False.elim hy
    · exact False.elim hx
    exact False.elim hx
  choose φ hφ using fun c => ink D a hs z B hz c (Q c) (T c) (hm c)
  obtain ⟨F,hF,hG,_⟩ := glue D a z B u Q j hSide he φ hφ
  exact ⟨F,hF,fun i h => (hG i).mp h⟩

include hs T he hSide in
theorem alive (i : Fin k) : word P p (u i).deck ≠ word P p 1 := by
  obtain ⟨F,hF,hG⟩ := tint D a hs u Q T j hSide he (fun x => p ≤ x.val)
    (fun _ hx => hx) (fun x _ hx _ => (x.isLt.not_ge hx).elim)
  have hsub : Subgroup.normalClosure (CuspDefect.freeSet P p) ≤ F.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨d,hd,rfl⟩
    exact (hF d).mpr hd
  exact fun h => hG i (hsub ((word_one P p _).mp h))

include hs T he hSide in
theorem distinct (i : Fin k) (v : Fin p) :
    word P p (u i).deck ≠ word P p (P.generator (v.castAdd n)) := by
  let z := fun x : Fin (p + n) => x = v.castAdd n ∨ p ≤ x.val
  obtain ⟨F,hF,hG⟩ := tint D a hs u Q T j hSide he z (fun _ hx => Or.inr hx) (by
    intro x y hx hy
    have h₁ := hx.resolve_right x.isLt.not_ge
    have h₂ := hy.resolve_right y.isLt.not_ge
    exact Fin.ext (congrArg (fun b : Fin (p + n) => b.val) (h₁.trans h₂.symm)))
  exact fun h => hG i (CuspPartition.kernel P p (v.castAdd n) _ h F
    ((hF _).mpr (Or.inl rfl)) (fun y hy => (hF y).mpr (Or.inr hy)))

end WP.V5.GenuineChildCut.TightAssignedLive
end

/-! A loop is separated from the other seams by keeping exactly its two
ends live. A non-loop is separated by killing its single end at each
incident chamber. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedApart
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

open TightAssigned CuspCarry PantsHolonomy WP.V5.CutComponentFamily

variable {p n k : ℕ} {R : CofiniteSurfaceGroup}
    (D : MulticurveCutData p k) (a : Fin n → Fin D.components)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))


open TightAssignedLive

theorem kernel_iff (P : PeripheralSystem R.val (p + n)) (x y : Deck R.val)
    (hc : word P p x = word P p y)
    {G : Type*} [Group G] (f : Deck R.val →* G)
    (hz : ∀ j, p ≤ j.val → f (P.generator j) = 1) : f x = 1 ↔ f y = 1 := by
  have hsub : Subgroup.normalClosure (CuspDefect.freeSet P p) ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, hj, rfl⟩
    exact hz j hj
  have he (a b : Deck R.val) (h : CuspDefect.relation P p a b) :
      (f a = 1) = (f b = 1) := by
    rcases h with h|h
    · exact propext ⟨PantsLeaf.conjugate f h,
        PantsLeaf.conjugate f (pslConjugateOrInverse_equivalence.symm h)⟩
    have hab : f (a * b⁻¹) = 1 := hsub h
    rw [map_mul, map_inv, mul_inv_eq_one] at hab
    rw [hab]
  let q := Quot.lift (fun a => f a = 1) he
  exact Iff.of_eq (congrArg q hc)

theorem loop_code (c : Fin D.components) {S : CofiniteSurfaceGroup}
    (Q : PeripheralSystem S.val ((TightAssigned.extend D a).boundaryCount c))
    (T : ReferencePants S Q (D.genus c)) (i : Fin k)
    (hl : D.edgeVertex (i, 0) = D.edgeVertex (i, 1)) :
    ∃ φ : Deck S.val →* D3, ∀ b : (TightAssigned.extend D a).Boundary c,
      IsConj (φ (Q.generator (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) b)))
        (code (pattern D a (fun _ => True) (fun e => e ≠ i) c b)) := by
  let E := Fintype.equivFin ((TightAssigned.extend D a).Boundary c)
  by_cases hc : D.edgeVertex (i, 0) = c
  · let s : (TightAssigned.extend D a).Boundary c := .inr ⟨(i, 0), hc⟩
    let t : (TightAssigned.extend D a).Boundary c := .inr ⟨(i, 1), hl.symm.trans hc⟩
    have hn : s ≠ t := by
      intro h
      have he : (0 : Fin 2) = 1 := congrArg (fun z => z.val.2) (Sum.inr.inj h)
      exact zero_ne_one he
    obtain ⟨φ,hφ⟩ := TightAssignedPair.pair Q T (E s) (E t) (E.injective.ne hn)
    refine ⟨φ, fun b => ?_⟩
    have hp : pattern D a (fun _ => True) (fun e => e ≠ i) c b =
        (E b ≠ E s ∧ E b ≠ E t) := by
      rw [Ne,Ne,E.injective.eq_iff,E.injective.eq_iff]
      rcases b with b|⟨⟨j,r⟩,h⟩
      · simp [pattern, s, t]
      by_cases hj : j = i
      · subst j
        fin_cases r <;> simp [pattern, s, t]
      refine propext ⟨fun _ => ?_, fun _ => hj⟩
      exact ⟨fun h => hj (congrArg (fun z => z.val.1) (Sum.inr.inj h)),
        fun h => hj (congrArg (fun z => z.val.1) (Sum.inr.inj h))⟩
    rw [hp]
    exact hφ (E b)
  refine ⟨1, fun b => ?_⟩
  have hp : pattern D a (fun _ => True) (fun e => e ≠ i) c b := by
    rcases b with b|⟨⟨j,r⟩,h⟩
    · exact trivial
    change j ≠ i
    intro he
    subst j
    apply hc
    change D.edgeVertex (i,r) = c at h
    fin_cases r
    · exact h
    exact hl.trans h
  rw [code_true hp]
  exact IsConj.refl _

variable {P : PeripheralSystem R.val (p + n)} (u : Fin k → PSLAxis R.val)
    {S : Fin D.components → CofiniteSurfaceGroup}
    (Q : ∀ c, PeripheralSystem (S c).val ((TightAssigned.extend D a).boundaryCount c))
    (T : ∀ c, ReferencePants (S c) (Q c) (D.genus c))
    (j : ∀ c, Deck (S c).val →* Deck R.val)
    (hSide : ∀ c, CuspTag.Side P u (TightAssigned.extend D a) c (Q c) (j c))
    (he : Extend (TightAssigned.extend D a) S Q j)


include hs T he hSide in
theorem seams : Injective (fun i => word P p (u i).deck) := by
  intro i l h
  by_cases hi : D.edgeVertex (i, 0) = D.edgeVertex (i, 1)
  · choose φ hφ using fun c => loop_code D a c (Q c) (T c) i hi
    obtain ⟨F,hF,hG,_⟩ := glue D a (fun _ => True) (fun e => e ≠ i) u Q j hSide he φ hφ
    have hh := kernel_iff P _ _ h F (fun r _ => (hF r).mpr trivial)
    by_contra hn
    exact ((hG i).mp (hh.mpr ((hG l).mpr (Ne.symm hn)))) rfl
  let b := fun z : Fin (p + n) => p ≤ z.val
  let d := fun z : Fin k => z = i
  have hh (c) : Sparse D a b d c := by
    rintro (x|⟨⟨x,r⟩,hx⟩) (y|⟨⟨y,s⟩,hy⟩) h₁ h₂
    · exact (x.val.isLt.not_ge h₁).elim
    · exact (x.val.isLt.not_ge h₁).elim
    · exact (y.val.isLt.not_ge h₂).elim
    change x = i at h₁
    change y = i at h₂
    subst x y
    have hrs : r = s := by
      fin_cases r <;> fin_cases s
      · rfl
      · exact (hi (hx.trans hy.symm)).elim
      · exact (hi (hy.trans hx.symm)).elim
      rfl
    subst s
    rfl
  choose φ hφ using fun c => ink D a hs b d (fun _ hz => hz) c (Q c) (T c) (hh c)
  obtain ⟨F,hF,hG,_⟩ := glue D a b d u Q j hSide he φ hφ
  have hz := kernel_iff P _ _ h F (fun r hr => (hF r).mpr hr)
  exact ((hG l).mp (hz.mp ((hG i).mpr rfl))).symm

end WP.V5.GenuineChildCut.TightAssignedApart
end

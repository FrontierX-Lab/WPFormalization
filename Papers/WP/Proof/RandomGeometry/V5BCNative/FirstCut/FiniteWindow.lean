import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.Window
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.ActualFinitePrefix

/-! Exact finite-Code cut decisions at every fully observed edge. The whole
terminal child is retained in the reconstruction; a cemetery is never a leaf. -/
noncomputable section
open Set
namespace WP.V5.Brownian.BC.FirstCut
open Common Common.Followup WP.V5.Brownian.BC.Geometry VertexRoot CyclicReroot

def prefixPath (h : ℕ) (p : PrefixData h) (m : ℕ) (hm : m≤h) : List Bool :=
  List.ofFn (fun i : Fin m => !(p ⟨i.val,lt_of_lt_of_le i.isLt hm⟩).1)

theorem prefixPath_snoc (h : ℕ) (p : PrefixData h) (m : ℕ) (hm : m<h) :
    prefixPath h p (m+1) (by omega) =
      prefixPath h p m hm.le ++ [!(p ⟨m,hm⟩).1] := by
  unfold prefixPath
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

theorem prefixPath_cons (h : ℕ) (p : PrefixData (h+1)) (m : ℕ) (hm : m≤h) :
    prefixPath (h+1) p (m+1) (by omega) =
      (!(p 0).1) :: prefixPath h (fun j => p j.succ) m hm := by
  unfold prefixPath
  rw [List.ofFn_succ]
  rfl

theorem graftPrefix_treeAfter_angles (h : ℕ) (p : PrefixData h) (T : AngleTree) (i : Fin h) :
    (treeAfter (graftPrefix h p T) (prefixPath h p i.val i.isLt.le)).bind treeRootAngles =
      some (spineAngles (p i)) := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    cases i using Fin.cases with
    | zero =>
      cases hb : (p 0).1 <;>
        simp [prefixPath,treeAfter,graftPrefix_succ,hb,treeRootAngles]
    | succ i =>
      change (treeAfter (graftPrefix (h+1) p T)
        (prefixPath (h+1) p (i.val+1) (by omega))).bind treeRootAngles =
          some (spineAngles (p i.succ))
      rw [prefixPath_cons]
      cases hb : (p 0).1 <;>
        simpa [treeAfter,graftPrefix_succ,hb,treeChild] using
          ih (fun j => p j.succ) i

lemma finitePrefix_trace_angles (t : FiniteTree) (h : ℕ) (p : PrefixData h) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h p T) (i : Fin h) :
    (trace (.inl t) (prefixPath h p i.val i.isLt.le)).bind
      (fun q => nodeAngles (.inl t) q.1) = some (spineAngles (p i)) := by
  rw [nodeAngles_projectTraceTree,projectTraceTree_trace,ht]
  exact graftPrefix_treeAfter_angles h p T i

lemma finitePrefix_validAddress (t : FiniteTree) (h : ℕ) (p : PrefixData h) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h p T) (i : Fin h) :
    ValidAddress (.inl t) (prefixPath h p i.val i.isLt.le) := by
  have ha := finitePrefix_trace_angles t h p T ht i
  change (trace (.inl t) (prefixPath h p i.val i.isLt.le)).isSome = true
  cases he : trace (.inl t) (prefixPath h p i.val i.isLt.le) with
  | none => rw [he] at ha; cases ha
  | some s => rfl

def finitePrefixVertex (t : FiniteTree) (h : ℕ) (p : PrefixData h) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h p T) (i : Fin h) : Vertex (.inl t) :=
  addressVertex (.inl t) (prefixPath h p i.val i.isLt.le) (finitePrefix_validAddress t h p T ht i)

theorem finitePrefixVertex_angles (t : FiniteTree) (h : ℕ) (p : PrefixData h) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h p T) (i : Fin h) :
    vertexAngles (.inl t) (finitePrefixVertex t h p T ht i) = some (spineAngles (p i)) :=
  finitePrefix_trace_angles t h p T ht i

theorem finitePrefixVertex_adjacent (t : FiniteTree) (h : ℕ) (p : PrefixData h) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h p T) (i : Fin (h-1)) :
    AdjacentSides (.inl t) (finitePrefixVertex t h p T ht ⟨i.val,by omega⟩)
      (continuationPort (p ⟨i.val,by omega⟩))
      (finitePrefixVertex t h p T ht ⟨i.val+1,by omega⟩) 0 := by
  refine ⟨rfl,prefixPath h p (i.val+1) (by omega),rfl,Or.inr ?_⟩
  refine ⟨prefixPath h p i.val (by omega),!(p ⟨i.val,by omega⟩).1,
    prefixPath_snoc h p i.val (by omega),rfl,?_⟩
  cases hb : (p ⟨i.val,by omega⟩).1 <;> simp [continuationPort,hb]

/-- On the actual reconstructed finite tree, two positive observed angle
pairs suffice to decide the original CutPair. Both endpoints are original
vertices, not newly inserted terminals. -/
theorem finitePrefix_CutPair_iff (t : FiniteTree) (h : ℕ) (p : PrefixData h) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h p T) (i : Fin (h-1))
    (hp : ∀ j : Fin h, 0 < finiteType (p j) ∧ 0 < continuationType (p j) ∧
      finiteType (p j)+continuationType (p j)<Real.pi) :
    CutPair (.inl t) (finitePrefixVertex t h p T ht ⟨i.val,by omega⟩)
      (continuationPort (p ⟨i.val,by omega⟩))
      (finitePrefixVertex t h p T ht ⟨i.val+1,by omega⟩) 0 ↔ prefixCut h p i := by
  have hangle (j : Fin h) : 0 < (spineAngles (p j)).1 ∧ 0 < (spineAngles (p j)).2 ∧
      (spineAngles (p j)).1+(spineAngles (p j)).2<Real.pi := by
    have hj := hp j
    cases hb : (p j).1
    · simpa [spineAngles,hb] using hj
    · have hs : continuationType (p j)+finiteType (p j)<Real.pi := by linarith [hj.2.2]
      simpa [spineAngles,hb] using ⟨hj.2.1,hj.1,hs⟩
  let a : Fin h := ⟨i.val,by omega⟩
  let b : Fin h := ⟨i.val+1,by omega⟩
  have hout : NonobtuseHalf (.inl t) (finitePrefixVertex t h p T ht a)
      (continuationPort (p a)) ↔ continuationType (p a)≤Real.pi/2 := by
    have ha := hangle a
    have hv := finitePrefixVertex_angles t h p T ht a
    cases hb : (p a).1
    · simpa [continuationPort,spineAngles,hb] using
        nonobtuse_right_iff (.inl t) _ _ hv ha.1 ha.2.1 ha.2.2
    · simpa [continuationPort,spineAngles,hb] using
        nonobtuse_left_iff (.inl t) _ _ hv ha.1 ha.2.1 ha.2.2
  have hin : NonobtuseHalf (.inl t) (finitePrefixVertex t h p T ht b) 0 ↔
      Real.pi/2≤finiteType (p b)+continuationType (p b) := by
    have ha := hangle b
    have hv := finitePrefixVertex_angles t h p T ht b
    have hh := nonobtuse_incoming_iff (.inl t) _ _ hv ha.1 ha.2.1 ha.2.2
    cases hb : (p b).1 <;> simpa [spineAngles,hb,add_comm] using hh
  constructor
  · intro hc
    exact ⟨hout.mp hc.2.1,hin.mp hc.2.2⟩
  · rintro ⟨hpa,hch⟩
    exact ⟨Or.inl (finitePrefixVertex_adjacent t h p T ht i),hout.mpr hpa,hin.mpr hch⟩

/-- Complete actual-object dictionary on a matching full prefix. The only
matching premise is literal equality of the two original prefix codes; all
angle, address and residual-size properties are then PROVED. No law field. -/
theorem actual_finite_infinite_CutPair_dictionary (h : ℕ) (q : MarkedFiniteTree) (w : Spine 0)
    (he : actualPrefixCode h q = Sum.inr (takePrefix h w.val)) (i : Fin (h-1)) :
    ∃ (T : AngleTree) (ht : decode q.1 q.2.1 = graftPrefix h (takePrefix h w.val) T),
      T.numLeaves = q.1.numLeaves-prefixMass h (takePrefix h w.val) ∧
      0 < T.numLeaves ∧ prefixMass h (takePrefix h w.val) < q.1.numLeaves ∧
      (CutPair (.inl ⟨q.1,q.2.1⟩)
        (finitePrefixVertex ⟨q.1,q.2.1⟩ h (takePrefix h w.val) T ht ⟨i.val,by omega⟩)
        (continuationPort (w.val i.val))
        (finitePrefixVertex ⟨q.1,q.2.1⟩ h (takePrefix h w.val) T ht ⟨i.val+1,by omega⟩) 0 ↔
       CutPair (.inr w) (spineVertex w i.val) (continuationPort (w.val i.val))
         (spineVertex w (i.val+1)) 0) := by
  obtain ⟨T,ht,hm,hpos,hlt⟩ := actual_live_prefix_reconstruction h q _ he
  refine ⟨T,ht,hm,hpos,hlt,?_⟩
  have hp (j : Fin h) : 0 < finiteType (takePrefix h w.val j) ∧
      0 < continuationType (takePrefix h w.val j) ∧
      finiteType (takePrefix h w.val j)+continuationType (takePrefix h w.val j)<Real.pi :=
    ⟨(w.property j.val).1,(w.property j.val).2.1,(w.property j.val).2.2.2.1⟩
  exact (finitePrefix_CutPair_iff ⟨q.1,q.2.1⟩ h (takePrefix h w.val) T ht i hp).trans
    (observedCut_literal h w i)

end WP.V5.Brownian.BC.FirstCut

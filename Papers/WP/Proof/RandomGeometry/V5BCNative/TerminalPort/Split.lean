import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPort.Frame

/-! The first observed cut along the actual context path. Its distinguished
black payload is the literal remaining context, with every other black
payload preserved. The child root belongs to the fixed observed context. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.TerminalPort
open Common WP.V5.Brownian.BC.Geometry ComponentPruning TerminalStability

def splitObserved : Context → AngleTree → Option (BlackContext × Context) :=
  WP.V5.BC.PrefixContext.rec (fun _ => none)
    (fun ab sibling rest I u =>
      let fixed := if cutAt ab.2 sibling then CroppedTree.blackLeaf sibling else crop sibling
      if rest≠.hole ∧ cutAt ab.1 (rest.plug u) then
        some (.left ab fixed .hole,rest)
      else (I u).map (fun q => (.left ab fixed q.1,q.2)))
    (fun ab sibling rest I u =>
      let fixed := if cutAt ab.1 sibling then CroppedTree.blackLeaf sibling else crop sibling
      if rest≠.hole ∧ cutAt ab.2 (rest.plug u) then
        some (.right ab fixed .hole,rest)
      else (I u).map (fun q => (.right ab fixed q.1,q.2)))

theorem splitObserved_left (ab : ℝ×ℝ) (sibling : AngleTree) (rest : Context) (u : AngleTree) :
    splitObserved (.left ab sibling rest) u =
      let fixed := if cutAt ab.2 sibling then CroppedTree.blackLeaf sibling else crop sibling
      if rest≠.hole ∧ cutAt ab.1 (rest.plug u) then some (.left ab fixed .hole,rest)
      else (splitObserved rest u).map (fun q => (.left ab fixed q.1,q.2)) := rfl

theorem splitObserved_right (ab : ℝ×ℝ) (sibling : AngleTree) (rest : Context) (u : AngleTree) :
    splitObserved (.right ab sibling rest) u =
      let fixed := if cutAt ab.1 sibling then CroppedTree.blackLeaf sibling else crop sibling
      if rest≠.hole ∧ cutAt ab.2 (rest.plug u) then some (.right ab fixed .hole,rest)
      else (splitObserved rest u).map (fun q => (.right ab fixed q.1,q.2)) := rfl

theorem observed_split_spec (c : Context) (u : AngleTree) (hc : ObservedCut c u) :
    ∃ b r, (∀ v, splitObserved c v=some (b,r)) ∧
      (∀ v, crop (c.plug v)=b.fill (r.plug v)) ∧ r≠.hole := by
  induction c with
  | hole => exact False.elim hc
  | left ab sibling rest ih =>
    have hn : rest≠.hole := by
      intro he
      rcases hc with h | h
      · exact h.2 he
      · rw [he] at h
        exact h
    let fixed := if cutAt ab.2 sibling then CroppedTree.blackLeaf sibling else crop sibling
    by_cases hu : cutAt ab.1 (rest.plug u)
    · refine ⟨.left ab fixed .hole,rest,?_,?_,hn⟩
      · intro v
        have hv := (cutAt_fixed_context rest hn u v ab.1).mp hu
        rw [splitObserved_left,ite_eq_left ⟨hn,hv⟩]
      · intro v
        have hv := (cutAt_fixed_context rest hn u v ab.1).mp hu
        change CroppedTree.cubic ab
          (if cutAt ab.1 (rest.plug v) then .blackLeaf (rest.plug v) else crop (rest.plug v)) fixed=_
        rw [ite_eq_left hv]
        rfl
    · obtain ⟨b,r,hs,hf,hr⟩ := ih (hc.resolve_left (fun h => hu h.1))
      refine ⟨.left ab fixed b,r,?_,?_,hr⟩
      · intro v
        have hv : ¬cutAt ab.1 (rest.plug v) := fun h => hu ((cutAt_fixed_context rest hn u v ab.1).mpr h)
        rw [splitObserved_left,ite_eq_right (fun h => hv h.2),hs v]
        rfl
      · intro v
        have hv : ¬cutAt ab.1 (rest.plug v) := fun h => hu ((cutAt_fixed_context rest hn u v ab.1).mpr h)
        change CroppedTree.cubic ab
          (if cutAt ab.1 (rest.plug v) then .blackLeaf (rest.plug v) else crop (rest.plug v)) fixed=_
        rw [ite_eq_right hv,hf v]
        rfl
  | right ab sibling rest ih =>
    have hn : rest≠.hole := by
      intro he
      rcases hc with h | h
      · exact h.2 he
      · rw [he] at h
        exact h
    let fixed := if cutAt ab.1 sibling then CroppedTree.blackLeaf sibling else crop sibling
    by_cases hu : cutAt ab.2 (rest.plug u)
    · refine ⟨.right ab fixed .hole,rest,?_,?_,hn⟩
      · intro v
        have hv := (cutAt_fixed_context rest hn u v ab.2).mp hu
        rw [splitObserved_right,ite_eq_left ⟨hn,hv⟩]
      · intro v
        have hv := (cutAt_fixed_context rest hn u v ab.2).mp hu
        change CroppedTree.cubic ab fixed
          (if cutAt ab.2 (rest.plug v) then .blackLeaf (rest.plug v) else crop (rest.plug v))=_
        rw [ite_eq_left hv]
        rfl
    · obtain ⟨b,r,hs,hf,hr⟩ := ih (hc.resolve_left (fun h => hu h.1))
      refine ⟨.right ab fixed b,r,?_,?_,hr⟩
      · intro v
        have hv : ¬cutAt ab.2 (rest.plug v) := fun h => hu ((cutAt_fixed_context rest hn u v ab.2).mpr h)
        rw [splitObserved_right,ite_eq_right (fun h => hv h.2),hs v]
        rfl
      · intro v
        have hv : ¬cutAt ab.2 (rest.plug v) := fun h => hu ((cutAt_fixed_context rest hn u v ab.2).mpr h)
        change CroppedTree.cubic ab fixed
          (if cutAt ab.2 (rest.plug v) then .blackLeaf (rest.plug v) else crop (rest.plug v))=_
        rw [ite_eq_right hv,hf v]
        rfl

/-- The complete saved remaining tree occupies the actual distinguished port;
all other saved trees agree at their original left/right addresses. -/
theorem observed_saved_forest (c : Context) (u : AngleTree) (hc : ObservedCut c u) :
    ∃ b r, (∀ v, splitObserved c v=some (b,r)) ∧ r≠.hole ∧
      (∀ v, blackPayloadAt (crop (c.plug v)) b.address=some (r.plug v)) ∧
      (∀ a, a≠b.address → ∀ v w,
        blackPayloadAt (crop (c.plug v)) a=blackPayloadAt (crop (c.plug w)) a) := by
  obtain ⟨b,r,hs,hf,hr⟩ := observed_split_spec c u hc
  refine ⟨b,r,hs,hr,?_,?_⟩
  · intro v
    rw [hf v]
    exact blackPayloadAt_fill b (r.plug v)
  · intro a ha v w
    rw [hf v,hf w]
    exact blackPayloadAt_fill_other b _ _ a ha

end WP.V5.Brownian.BC.TerminalPort

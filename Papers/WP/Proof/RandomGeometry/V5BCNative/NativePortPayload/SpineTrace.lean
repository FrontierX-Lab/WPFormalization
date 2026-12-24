import Papers.WP.Proof.RandomGeometry.V5BCNative.NativePortPayload.Incidence

/-! Literal inverse of the original full trace at a spine state. The
initial angle is external, not a hidden trajectory coordinate. -/
noncomputable section
namespace WP.V5.Brownian.BC.NativePortPayload
open Common FirstCut HeadBlob
open WP.V5.Brownian.BC.Geometry

theorem finite_trace_not_spine (c : Code) (t : AngleTree) (L : ℝ) (p : List Bool) (m : ℕ) (K : ℝ) :
    traceFrom c (.finite t,L) p≠some (.spine m,K) := by
  induction p generalizing t L with
  | nil => intro h;cases h
  | cons b p ih =>
    cases t with
    | nil =>
      intro ht
      simp only [traceFrom,List.foldl_cons,nextState,Option.bind_some,Option.map_none] at ht
      rw [List.foldl_fixed' (fun _ => rfl)] at ht
      cases ht
    | node ab l r =>
      cases b
      · simpa [traceFrom,List.foldl_cons,nextState] using
          ih l (L+leftLabelIncrement ab.1 ab.2)
      · simpa [traceFrom,List.foldl_cons,nextState] using
          ih r (L+rightLabelIncrement ab.1 ab.2)

theorem spine_trace_path (w : Spine 0) (i : ℕ) (L : ℝ) (p : List Bool) (m : ℕ) (K : ℝ)
    (ht : traceFrom (.inr w) (.spine i,L) p=some (.spine m,K)) :
    m=i+p.length ∧ p=directionWindow w i p.length := by
  induction p generalizing i L with
  | nil =>
    have hm := TraceState.spine.inj (congrArg Prod.fst (Option.some.inj ht))
    exact ⟨by simpa only [List.length_nil,Nat.add_zero] using hm.symm,rfl⟩
  | cons b p ih =>
    cases hb : (w.val i).1 <;> cases b
    · exact False.elim (finite_trace_not_spine (.inr w)
        (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2)
        (L+leftLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p m K
        (by simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using ht))
    · obtain ⟨hm,hp⟩ := ih (i+1)
        (L+rightLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2)
        (by simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using ht)
      refine ⟨by simp only [List.length_cons];omega,?_⟩
      simpa only [List.length_cons,directionWindow_succ,hb,Bool.not_false] using congrArg (true::·) hp
    · obtain ⟨hm,hp⟩ := ih (i+1)
        (L+leftLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2)
        (by simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using ht)
      refine ⟨by simp only [List.length_cons];omega,?_⟩
      simpa only [List.length_cons,directionWindow_succ,hb,Bool.not_true] using congrArg (false::·) hp
    · exact False.elim (finite_trace_not_spine (.inr w)
        (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2)
        (L+rightLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p m K
        (by simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using ht))

/-- A spine state is reached at its one original stored address, with its
same accumulated label. No alternative tail decoder is a parameter. -/
theorem actual_trace_spine_path (w : Spine 0) (p : List Bool) (m : ℕ) (L : ℝ)
    (ht : trace (.inr w) p=some (.spine m,L)) :
    p=spinePath w m ∧ L=spineRelativeLabel w m := by
  obtain ⟨hm,hp⟩ := spine_trace_path w 0 0 p m L ht
  simp only [Nat.zero_add] at hm
  have hpath : p=spinePath w m := by
    rw [hm]
    simpa only [directionWindow_zero_start] using hp
  refine ⟨hpath,?_⟩
  rw [hpath] at ht
  exact congrArg Prod.snd (Option.some.inj (ht.symm.trans (trace_spinePath w m)))

end WP.V5.Brownian.BC.NativePortPayload

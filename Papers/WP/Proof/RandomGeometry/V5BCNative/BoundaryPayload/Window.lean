import Papers.WP.Proof.RandomGeometry.V5BCNative.BoundaryPayload.FiniteTrace

/-! Whole literal finite payloads outside the terminal region of the
already observed window. Every terminal tree remains arbitrary. -/
noncomputable section
namespace WP.V5.Brownian.BC.BoundaryPayload
open Common FirstCut HeadBlob
open WP.V5.Brownian.BC.Geometry

theorem finite_payload_graft_window (w : Spine 0) (c : Code) (i h : ℕ)
    (T : AngleTree) (L : ℝ) (p : List Bool)
    (hp : ¬ (directionWindow w i h).IsPrefix p) (t : AngleTree) (K : ℝ)
    (ht : traceFrom (.inr w) (.spine i,L) p=some (.finite t,K)) :
    traceFrom c (.finite (graftPrefix h (stepWindow w i h) T),L) p=some (.finite t,K) := by
  induction h generalizing i L p with
  | zero => exact False.elim (hp (by simp [directionWindow]))
  | succ h ih =>
    cases p with
    | nil => cases ht
    | cons b p =>
      have htail : b=!(w.val i).1 → ¬ (directionWindow w (i+1) h).IsPrefix p := by
        intro hb he
        apply hp
        rw [directionWindow_succ,hb]
        exact List.cons_prefix_cons.mpr ⟨rfl,he⟩
      rw [graftPrefix_succ,stepWindow_tail]
      have he0 : stepWindow w i (h+1) 0=w.val i := by simp [stepWindow]
      rw [he0]
      cases hb : (w.val i).1 <;> cases b
      · have he := traceFrom_finite_sameCode c (.inr w)
          (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2)
          (L + leftLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p
        have ht' : traceFrom (.inr w)
            (.finite (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2),
              L + leftLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p=
                some (.finite t,K) := by
          simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using ht
        simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using he.trans ht' 
      · have ht' : traceFrom (.inr w)
            (.spine (i+1),L + rightLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p=
              some (.finite t,K) := by
          simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using ht
        simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using
          ih (i+1) _ p (htail (by simp [hb])) ht'
      · have ht' : traceFrom (.inr w)
            (.spine (i+1),L + leftLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p=
              some (.finite t,K) := by
          simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using ht
        simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using
          ih (i+1) _ p (htail (by simp [hb])) ht'
      · have he := traceFrom_finite_sameCode c (.inr w)
          (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2)
          (L + rightLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p
        have ht' : traceFrom (.inr w)
            (.finite (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2),
              L + rightLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p=
                some (.finite t,K) := by
          simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using ht
        simpa [traceFrom,List.foldl_cons,nextState,spineAngles,hb] using he.trans ht' 

end WP.V5.Brownian.BC.BoundaryPayload

import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.Finiteness

noncomputable section
namespace WP.V5.Brownian.BC.HeadBlob
open WP.V5.Brownian.BC.Geometry VertexRoot FirstCut Common

/-- Full literal node angles and accumulated root-relative label; `none`
still distinguishes an invalid address from a valid leaf. -/
def observeFrom (c : Code) (z : TraceState × ℝ) (p : List Bool) :
    Option (Option (ℝ × ℝ) × ℝ) :=
  (traceFrom c z p).map (fun q => (nodeAngles c q.1,q.2))

theorem observeFrom_finite (c d : Code) (t : AngleTree) (L : ℝ) (p : List Bool) :
    observeFrom c (.finite t,L) p = observeFrom d (.finite t,L) p := by
  induction p generalizing t L with
  | nil => cases t <;> rfl
  | cons b p ih =>
    cases t with
    | nil =>
      simp only [observeFrom,traceFrom,List.foldl_cons,nextState,Option.bind_some,Option.map_none]
      rw [List.foldl_fixed' (fun _ => rfl),List.foldl_fixed' (fun _ => rfl)]
      rfl
    | node ab l r =>
      cases b
      · simpa [observeFrom,traceFrom,List.foldl_cons,nextState] using
          ih l (L + leftLabelIncrement ab.1 ab.2)
      · simpa [observeFrom,traceFrom,List.foldl_cons,nextState] using
          ih r (L + rightLabelIncrement ab.1 ab.2)

def stepWindow (w : Spine 0) (i h : ℕ) : PrefixData h := fun j => w.val (i+j.val)
def directionWindow (w : Spine 0) (i h : ℕ) : List Bool :=
  List.ofFn (fun j : Fin h => !(w.val (i+j.val)).1)

theorem stepWindow_tail (w : Spine 0) (i h : ℕ) :
    (fun j : Fin h => stepWindow w i (h+1) j.succ) = stepWindow w (i+1) h := by
  funext j
  simp only [stepWindow,Fin.val_succ]
  apply congrArg w.val
  omega

theorem directionWindow_succ (w : Spine 0) (i h : ℕ) :
    directionWindow w i (h+1) = (!(w.val i).1) :: directionWindow w (i+1) h := by
  simp only [directionWindow,List.ofFn_succ,Fin.val_zero,Nat.add_zero,Fin.val_succ]
  congr 1
  apply congrArg List.ofFn
  funext j
  have he : i+(j.val+1) = (i+1)+j.val := by omega
  rw [he]

theorem directionWindow_zero_start (w : Spine 0) (h : ℕ) :
    directionWindow w 0 h = spinePath w h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [directionWindow,List.ofFn_succ',List.concat_eq_append]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.zero_add]
    have hi : (List.ofFn (fun j : Fin h => !(w.val j.val).1)) = spinePath w h := by
      simpa only [directionWindow,Nat.zero_add] using ih
    rw [hi,spinePath_succ]

/-- Outside the terminal descendant region the full observed angles and
relative labels agree, for EVERY terminal tree. It includes complete side
trees, not merely their sizes or the angular spine sequence. -/
theorem observe_graft_window (w : Spine 0) (c : Code) (i h : ℕ)
    (T : AngleTree) (L : ℝ) (p : List Bool)
    (hp : ¬ (directionWindow w i h).IsPrefix p) :
    observeFrom c (.finite (graftPrefix h (stepWindow w i h) T),L) p =
      observeFrom (.inr w) (.spine i,L) p := by
  induction h generalizing i L p with
  | zero => exact False.elim (hp (by simp [directionWindow]))
  | succ h ih =>
    cases p with
    | nil =>
      cases hb : (w.val i).1 <;>
        simp [observeFrom,traceFrom,graftPrefix_succ,stepWindow,nodeAngles,hb]
    | cons b p =>
      have htail : b = !(w.val i).1 → ¬ (directionWindow w (i+1) h).IsPrefix p := by
        intro hb ht
        apply hp
        rw [directionWindow_succ,hb]
        exact List.cons_prefix_cons.mpr ⟨rfl,ht⟩
      rw [graftPrefix_succ,stepWindow_tail]
      have he0 : stepWindow w i (h+1) 0 = w.val i := by simp [stepWindow]
      rw [he0]
      cases hb : (w.val i).1 <;> cases b
      · simpa [observeFrom,traceFrom,List.foldl_cons,nextState,spineAngles,hb] using
          observeFrom_finite c (.inr w)
            (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2)
            (L + leftLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p
      · simpa [observeFrom,traceFrom,List.foldl_cons,nextState,spineAngles,hb] using
          ih (i+1) (L + rightLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2)
            p (htail (by simp [hb]))
      · simpa [observeFrom,traceFrom,List.foldl_cons,nextState,spineAngles,hb] using
          ih (i+1) (L + leftLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2)
            p (htail (by simp [hb]))
      · simpa [observeFrom,traceFrom,List.foldl_cons,nextState,spineAngles,hb] using
          observeFrom_finite c (.inr w)
            (decode (sideTree (w.val i)).1 (sideTree (w.val i)).2)
            (L + rightLabelIncrement (spineAngles (w.val i)).1 (spineAngles (w.val i)).2) p

end WP.V5.Brownian.BC.HeadBlob

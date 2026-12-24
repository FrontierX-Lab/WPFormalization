import Papers.WP.Proof.RandomGeometry.V5BCNative.RootChildObservation.Relabel

/-! ALL descendant observations of the SAME actual selected infinite child,
not a resampled process or a desired forest-law premise. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootChildObservation
open Common HeadBlob FirstCut
open WP.V5.Brownian.BC.Geometry

lemma observeFrom_spine_tail (w v : Spine 0) (m : ℕ)
    (ht : ∀ n : ℕ,w.val (m+n)=v.val n) (n : ℕ) (L : ℝ) (p : List Bool) :
    observeFrom (.inr w) (.spine (m+n),L) p=observeFrom (.inr v) (.spine n,L) p := by
  induction p generalizing n L with
  | nil => simp [observeFrom,traceFrom,nodeAngles,ht n]
  | cons b p ih =>
    have hindex : m+(n+1)=(m+n)+1 := by omega
    have hc (A : ℝ) : observeFrom (.inr w) (.spine ((m+n)+1),A) p=
        observeFrom (.inr v) (.spine (n+1),A) p := by
      simpa only [hindex] using ih (n+1) A
    have hv : v.val n=w.val (m+n) := (ht n).symm
    have hd : decode (sideTree (v.val n)).1 (sideTree (v.val n)).2=
        decode (sideTree (w.val (m+n))).1 (sideTree (w.val (m+n))).2 :=
      congrArg (fun s : SpineStep => decode (sideTree s).1 (sideTree s).2) hv
    rw [observeFrom_cons,observeFrom_cons]
    cases hb : (w.val (m+n)).1 <;> cases b
    · simpa [nextState,hv,hd,hb] using
        observeFrom_finite (.inr w) (.inr v)
          (decode (sideTree (w.val (m+n))).1 (sideTree (w.val (m+n))).2)
          (L+leftLabelIncrement (spineAngles (w.val (m+n))).1 (spineAngles (w.val (m+n))).2) p
    · simpa [nextState,hv,hd,hb] using
        hc (L+rightLabelIncrement (spineAngles (w.val (m+n))).1 (spineAngles (w.val (m+n))).2)
    · simpa [nextState,hv,hd,hb] using
        hc (L+leftLabelIncrement (spineAngles (w.val (m+n))).1 (spineAngles (w.val (m+n))).2)
    · simpa [nextState,hv,hd,hb] using
        observeFrom_finite (.inr w) (.inr v)
          (decode (sideTree (w.val (m+n))).1 (sideTree (w.val (m+n))).2)
          (L+rightLabelIncrement (spineAngles (w.val (m+n))).1 (spineAngles (w.val (m+n))).2) p

lemma actual_infinite_subtree_observation (w v : Spine 0) (a : List Bool) (m : ℕ) (L : ℝ)
    (ha : trace (.inr w) a=some (.spine m,L))
    (ht : ∀ n : ℕ,w.val (m+n)=v.val n) (p : List Bool) :
    (trace (.inr w) (a++p)).map (fun q => (nodeAngles (.inr w) q.1,q.2))=
      ((trace (.inr v) p).map (fun q => (nodeAngles (.inr v) q.1,q.2))).map (fun q => (q.1,q.2+L)) := by
  rw [trace_append (.inr w) a p _ ha]
  change observeFrom (.inr w) (.spine m,L) p=_
  have he := observeFrom_spine_tail w v m ht 0 L p
  simp only [Nat.add_zero] at he
  rw [he]
  have hL := observeFrom_add_label (.inr v) (.spine 0) 0 L p
  simp only [zero_add] at hL
  exact hL

end WP.V5.Brownian.BC.RootChildObservation

import Papers.WP.Proof.Local.LabelledPositiveGenusCount.Actual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.LabelledPositiveCount
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.TrueCutRecording
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.PositiveCutCount WP.V5.RawFibre

/-- A single explicit genus threshold works for ALL bounded labelled
incidence maps and original root types. -/
theorem bounded_genus_threshold {K M r q : ℕ} (_S : CutSkeleton r q)
    (c : Fin q) (h : ℕ) (hr : r≤K) (hq : q≤K+1) (hh : h≤M) :
    2*genusDeficit r q {c} (fun _=>h)+(Finset.univ\{c}).card+16≤
      2*(M+K+1)+(K+1)+16 := by
  have hs : (Finset.univ\{c}).card≤q := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.sdiff_subset (s:=Finset.univ) (t:={c}))
  have hd : genusDeficit r q {c} (fun _=>h)≤M+K+1 := by
    simp only [genusDeficit,Finset.sum_singleton]
    omega
  omega

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (hs : Stable g n)

/-- Every ACTUAL ordered Window admitting a bounded connected-star
realization with positive root genus is counted without reordering its edges.
The full numeric class membership is produced, never given as old orbitMem. -/
theorem actual_bounded_labelled_window_counted
    (K M : ℕ) (S : CutSkeleton r q) (hS : S.Connected) (c : Fin q)
    (hCover : ∀e,S.edgeVertex (e,0)=c ∨ S.edgeVertex (e,1)=c)
    (h a : ℕ) (hpos : 0<h) (hstable : Stable h (S.degree c+a))
    (hr : r≤K) (hq : q≤K+1) (hh : h≤M) (ha : a≤M)
    (hlarge : 2*(M+K+1)+(K+1)+16≤g)
    (W : ℝ) (X : G.Moduli g n (fun _=>0)) (sigma : Window (A.model g n X) r W)
    (R : S.Realization (descriptor (A.model g n X) (hc g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) sigma))
    (hRoot : R.genus c=h) (hCusps : cutCuspHistogram R.cusps c=a) :
    1≤actualAllPositiveGraphCount W0 T hs K M W X := by
  have hp : 1≤actualClassSubsetCount W0 T hs S {c} (fun _=>h)
      (rootedClassSet T S {c} (fun _=>h) (fun _=>a)) W X :=
    actual_window_realization_counted W0 T hs S hS {c} (Finset.singleton_nonempty _)
      (fun _=>h) (fun _=>a)
      ((bounded_genus_threshold S c h hr hq hh).trans hlarge) W X sigma R
      (by simpa only [Finset.mem_singleton,forall_eq] using hRoot)
      (by simpa only [Finset.mem_singleton,forall_eq] using hCusps)
  let i : GraphIndex K M:=⟨⟨r,by omega⟩,⟨q,by omega⟩,c,⟨h,by omega⟩,⟨a,by omega⟩,S.edgeVertex⟩
  have heS : graphSkeleton i=S:=by cases S; rfl
  have hi : Valid i:=by
    simpa only [Valid,heS,graphRoot,graphGenus,graphCusps,i] using
      (show S.Connected ∧ (∀e,S.edgeVertex (e,0)=c ∨ S.edgeVertex (e,1)=c) ∧
        0<h ∧ Stable h (S.degree c+a) from ⟨hS,hCover,hpos,hstable⟩)
  have ht : 1≤actualPositiveGraphTerm W0 T hs i W X:=by
    unfold actualPositiveGraphTerm
    rw [ite_eq_left hi]
    change 1≤actualClassSubsetCount W0 T hs (graphSkeleton i) {c} (fun _=>h)
      (rootedClassSet T (graphSkeleton i) {c} (fun _=>h) (fun _=>a)) W X
    rw [heS]
    exact hp
  unfold actualAllPositiveGraphCount
  exact ht.trans (Finset.single_le_sum
    (fun t _=>(bot_le : 0≤actualPositiveGraphTerm W0 T hs t W X)) (Finset.mem_univ i))

end WP.V5.Local.LabelledPositiveCount

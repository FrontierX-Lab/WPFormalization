import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstRecordExact.Observed
import Papers.WP.Proof.RandomGeometry.V5BCNative.CutLiteralSupport.Event
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPortFinite.Actual

/-! Exact retained frame, surviving original address and complete saved
forest at the actual first CutPair. No new probabilistic law is assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.FirstRecordExact
open Common TerminalStability TerminalPort ComponentPruning FirstHalfFactor
open WP.V5.Brownian.BC.Geometry FirstCut FixedCutProduct CutLiteralSupport

/-- Resolves the old existential observed record to its exact parent-only
frame and exact complete next-step residual, simultaneously for every T. -/
theorem first_record_full_forest (i : ℕ) (p : PrefixData (i+2))
    (hn : NoEarlierCut i (parentPrefix i p))
    (hc : continuationType (parentPrefix i p (Fin.last i))≤Real.pi/2 ∧
      Real.pi/2≤finiteType (firstChildStep i p)+continuationType (firstChildStep i p)) :
    (∀ T, crop ((actualContext (i+2) p).plug T)=
      (parentFrame i (parentPrefix i p)).fill (fullChild i p T)) ∧
    (∀ T, blackPayloadAt (crop ((actualContext (i+2) p).plug T))
      (parentFrame i (parentPrefix i p)).address=some (fullChild i p T)) ∧
    (∀ a, a≠(parentFrame i (parentPrefix i p)).address → ∀ u v,
      blackPayloadAt (crop ((actualContext (i+2) p).plug u)) a=
        blackPayloadAt (crop ((actualContext (i+2) p).plug v)) a) := by
  obtain ⟨b,r,hs,_,hf,hp,ho⟩ := actual_prefix_port_record (i+2) p ⟨i,by omega⟩ hc
  have he := Option.some.inj (hs.symm.trans (nativePrefixRecord_first i p hn hc))
  have hb := (Prod.mk.inj he).1
  have hr := (Prod.mk.inj he).2
  subst b
  subst r
  refine ⟨?_,?_,ho⟩
  · intro T
    exact (hf T).trans (congrArg (parentFrame i (parentPrefix i p)).fill
      (residualContext_plug i p T))
  · intro T
    exact (hp T).trans (congrArg some (residualContext_plug i p T))

theorem spinePath_ofFn (w : Spine 0) (n : ℕ) :
    spinePath w n=List.ofFn (fun j : Fin n => !(w.val j).1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spinePath_succ,ih]
    conv_rhs => rw [List.ofFn_succ']
    rw [List.concat_eq_append]
    rfl

/-- The recorded surviving port is EXACTLY the original spine vertex i+1,
not merely an arbitrary port with the correct depth or label. -/
theorem parentFrame_original_address (w : Spine 0) (i : ℕ) :
    (parentFrame i (takePrefix (i+1) w.val)).address=spinePath w (i+1) := by
  rw [parentFrame_address,spinePath_ofFn]
  rfl

/-- Whole forest statement indexed by the actual original first cut. Both
stored orientations and the full child step i+1 remain literal. -/
theorem actual_first_cut_record_forest (w : Spine 0) (i : ℕ)
    (hi : firstLiteralSpineCut w=(i : ℕ∞)) :
    nativePrefixRecord (i+2) (takePrefix (i+2) w.val)=
      some (parentFrame i (takePrefix (i+1) w.val),
        residualContext i (takePrefix (i+2) w.val)) ∧
    (parentFrame i (takePrefix (i+1) w.val)).address=spinePath w (i+1) ∧
    (∀ T, blackPayloadAt (crop ((actualContext (i+2) (takePrefix (i+2) w.val)).plug T))
      (spinePath w (i+1))=some (fullChild i (takePrefix (i+2) w.val) T)) ∧
    (∀ a, a≠spinePath w (i+1) → ∀ u v,
      blackPayloadAt (crop ((actualContext (i+2) (takePrefix (i+2) w.val)).plug u)) a=
        blackPayloadAt (crop ((actualContext (i+2) (takePrefix (i+2) w.val)).plug v)) a) := by
  have he := (earliestCutEvent_iff_literal_first w i).mpr hi
  have hn : NoEarlierCut i (parentPrefix i (takePrefix (i+2) w.val)) := he.1
  have hc : continuationType (parentPrefix i (takePrefix (i+2) w.val) (Fin.last i))≤Real.pi/2 ∧
      Real.pi/2≤finiteType (firstChildStep i (takePrefix (i+2) w.val))+
        continuationType (firstChildStep i (takePrefix (i+2) w.val)) := he.2
  have ha := parentFrame_original_address w i
  have hf := first_record_full_forest i (takePrefix (i+2) w.val) hn hc
  refine ⟨nativePrefixRecord_first i _ hn hc,ha,?_,?_⟩
  · intro T
    rw [←ha]
    exact hf.2.1 T
  · intro a hna u v
    exact hf.2.2 a (fun h => hna (h.trans ha)) u v

/-- SAME original marked finite tree, genuine live/cemetery algorithm, and
strictly positive exact N-M residual. The surviving child retains step i+1. -/
theorem actual_finite_first_record (i : ℕ) (q : MarkedFiniteTree) (p : PrefixData (i+2))
    (hp : Common.Followup.actualPrefixCode (i+2) q=Sum.inr p)
    (hn : NoEarlierCut i (parentPrefix i p))
    (hc : continuationType (parentPrefix i p (Fin.last i))≤Real.pi/2 ∧
      Real.pi/2≤finiteType (firstChildStep i p)+continuationType (firstChildStep i p)) :
    ∃ T : AngleTree, decode q.1 q.2.1=graftPrefix (i+2) p T ∧
      T.numLeaves=q.1.numLeaves-prefixMass (i+2) p ∧ 0<T.numLeaves ∧
      prefixMass (i+2) p<q.1.numLeaves ∧
      TerminalPortFinite.finiteHeadRecord (i+2) q=
        some (parentFrame i (parentPrefix i p),residualContext i p) ∧
      crop (decode q.1 q.2.1)=(parentFrame i (parentPrefix i p)).fill (fullChild i p T) ∧
      blackPayloadAt (crop (decode q.1 q.2.1)) (parentFrame i (parentPrefix i p)).address=
        some (fullChild i p T) ∧
      (∀ a, a≠(parentFrame i (parentPrefix i p)).address → ∀ U,
        blackPayloadAt (crop (decode q.1 q.2.1)) a=
          blackPayloadAt (crop (graftPrefix (i+2) p U)) a) := by
  obtain ⟨T,hT,hs,hpos,hM⟩ := FirstCut.actual_live_prefix_reconstruction (i+2) q p hp
  have hf := first_record_full_forest i p hn hc
  have hre := (TerminalPortFinite.finiteHeadRecord_live (i+2) q p hp).trans
    (nativePrefixRecord_first i p hn hc)
  refine ⟨T,hT,hs,hpos,hM,hre,?_,?_,?_⟩
  · rw [hT]
    simpa only [TerminalPortFinite.actualContext_plug_eq_graftPrefix] using hf.1 T
  · rw [hT]
    simpa only [TerminalPortFinite.actualContext_plug_eq_graftPrefix] using hf.2.1 T
  · intro a ha U
    rw [hT]
    simpa only [TerminalPortFinite.actualContext_plug_eq_graftPrefix] using hf.2.2 a ha T U

end WP.V5.Brownian.BC.FirstRecordExact

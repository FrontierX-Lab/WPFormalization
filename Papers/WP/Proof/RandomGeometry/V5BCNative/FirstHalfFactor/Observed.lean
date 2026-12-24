import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstHalfFactor.Window

/-! Exact two-step detection gives a cut-parent frame independent of the
WHOLE cut child. This is the deterministic input for a fixed-index Markov
and root-cone calculation, not an asserted independence or stopping law. -/
noncomputable section
namespace WP.V5.Brownian.BC.FirstHalfFactor
open Common WP.V5.Brownian.BC.Geometry ComponentPruning TerminalPort FirstCut
open TerminalPortIndex

theorem detected_first_cut_factor (i : ℕ) (p : PrefixData (i+2))
    (hn : NoEarlierCut i (parentPrefix i p))
    (hc : continuationType (parentPrefix i p (Fin.last i))≤Real.pi/2 ∧
      Real.pi/2≤finiteType (firstChildStep i p)+continuationType (firstChildStep i p)) :
    ∃ b : BlackContext, (∀ U : AngleTree, incomingNonobtuse U →
        crop (graftPrefix (i+1) (parentPrefix i p) U)=b.fill U) ∧
      (∀ T : AngleTree, crop (graftPrefix (i+2) p T)=b.fill (fullChild i p T)) ∧
      (∀ T : AngleTree, blackPayloadAt (crop (graftPrefix (i+2) p T)) b.address=
        some (fullChild i p T)) := by
  obtain ⟨b,hb⟩ := first_cut_parent_factor i (parentPrefix i p) hc.1 hn
  refine ⟨b,hb,?_,?_⟩
  · intro T
    rw [graft_split_last]
    exact hb _ ((fullChild_incoming i p T).mpr hc.2)
  · intro T
    rw [graft_split_last,hb _ ((fullChild_incoming i p T).mpr hc.2)]
    exact blackPayloadAt_fill b _

/-- Changing the complete nonobtuse child, including its ROOT step, does
not change the original retained patch/all angles or any other saved child.
The detector still reads two steps; this does not make it a one-step time. -/
theorem first_cut_child_root_step_not_in_head (i : ℕ) (p : PrefixData (i+1))
    (hn : NoEarlierCut i p) (hc : continuationType (p (Fin.last i))≤Real.pi/2)
    (red : Bool) (U V : AngleTree) (hU : incomingNonobtuse U) (hV : incomingNonobtuse V) :
    candidateSeed (crop (graftPrefix (i+1) p U)) red=
      candidateSeed (crop (graftPrefix (i+1) p V)) red ∧
    ∃ b : BlackContext, crop (graftPrefix (i+1) p U)=b.fill U ∧
      crop (graftPrefix (i+1) p V)=b.fill V ∧
      ∀ a, a≠b.address → blackPayloadAt (crop (graftPrefix (i+1) p U)) a=
        blackPayloadAt (crop (graftPrefix (i+1) p V)) a := by
  obtain ⟨b,hb⟩ := first_cut_parent_factor i p hc hn
  refine ⟨?_,b,hb U hU,hb V hV,?_⟩
  · rw [hb U hU,hb V hV]
    exact fill_candidateSeed_stable b red U V
  · intro a ha
    rw [hb U hU,hb V hV]
    exact blackPayloadAt_fill_other b U V a ha

end WP.V5.Brownian.BC.FirstHalfFactor

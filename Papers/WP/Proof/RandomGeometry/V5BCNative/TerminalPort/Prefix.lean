import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPort.Split

/-! The original two-step prefix detector supplies the literal surviving
port and full saved forest. Zero depth/cemetery is not declared a success;
the valid Fin(h-1) detector index enforces h>=2. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalPort
open Common WP.V5.Brownian.BC.Geometry ComponentPruning TerminalStability

/-- The nil is only a deterministic reference for selecting the observed
cut. Under the actual numeric detector the result is identical for EVERY
real terminal tree; nil does not replace the saved terminal subtree. -/
def nativePrefixRecord (h : ℕ) (p : PrefixData h) : Option (BlackContext×Context) :=
  splitObserved (actualContext h p) .nil

theorem actual_prefix_port_record (h : ℕ) (p : PrefixData h) (i : Fin (h-1))
    (hc : continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩)) :
    ∃ b r, nativePrefixRecord h p=some (b,r) ∧ r≠.hole ∧
      (∀ T, crop ((actualContext h p).plug T)=b.fill (r.plug T)) ∧
      (∀ T, blackPayloadAt (crop ((actualContext h p).plug T)) b.address=some (r.plug T)) ∧
      (∀ a, a≠b.address → ∀ u v,
        blackPayloadAt (crop ((actualContext h p).plug u)) a=
          blackPayloadAt (crop ((actualContext h p).plug v)) a) := by
  have ho := actual_prefix_observedCut h p i (BinaryTree.nil) hc
  obtain ⟨b,r,hs,hf,hr⟩ := observed_split_spec _ .nil ho
  refine ⟨b,r,hs .nil,hr,hf,?_,?_⟩
  · intro T
    rw [hf T]
    exact blackPayloadAt_fill b (r.plug T)
  · intro a ha u v
    rw [hf u,hf v]
    exact blackPayloadAt_fill_other b _ _ a ha

/-- Restoring the saved forest gives the SAME original complete tree,
including the real suffix at the marked port. No decoder parameter occurs. -/
theorem actual_prefix_restore_record (h : ℕ) (p : PrefixData h) (i : Fin (h-1))
    (hc : continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩)) :
    ∃ b r, nativePrefixRecord h p=some (b,r) ∧ r≠.hole ∧
      ∀ T, (actualContext h p).plug T=b.restoreContext.plug (r.plug T) := by
  obtain ⟨b,r,hs,hr,hf,_,_⟩ := actual_prefix_port_record h p i hc
  refine ⟨b,r,hs,hr,?_⟩
  intro T
  calc
    (actualContext h p).plug T=restore (crop ((actualContext h p).plug T)) := (restore_crop _).symm
    _=restore (b.fill (r.plug T)) := congrArg restore (hf T)
    _=b.restoreContext.plug (r.plug T) := restore_fill b _

/-- The original incoming-root half test is fixed as well, so an incoming
red root cannot change when the arbitrary terminal is replaced. -/
theorem actual_prefix_incoming_stable (h : ℕ) (p : PrefixData (h+1)) (u v : AngleTree) :
    incomingNonobtuse ((actualContext (h+1) p).plug u) ↔
      incomingNonobtuse ((actualContext (h+1) p).plug v) :=
  (actualContext_incoming h p u).trans (actualContext_incoming h p v).symm

end WP.V5.Brownian.BC.TerminalPort

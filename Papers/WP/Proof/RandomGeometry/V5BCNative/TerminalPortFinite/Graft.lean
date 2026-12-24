import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.FiniteGraft
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalPort.Patch

/-! The context record is identified with the original literal finite graft,
with the complete terminal tree kept. No new finite decoder or law. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalPortFinite
open Common WP.V5.Brownian.BC.Geometry ComponentPruning TerminalStability TerminalPort FirstCut

theorem actualContext_plug_eq_graftPrefix (h : ℕ) (p : PrefixData h) (T : AngleTree) :
    (actualContext h p).plug T=graftPrefix h p T := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [actualContext_succ,graftPrefix_succ]
    cases hb : (p 0).1 <;>
      simp only [hb,Bool.false_eq_true,ite_false,ite_true,spineAngles,
        WP.V5.BC.PrefixContext.plug,ih]

theorem graft_rootHeadSeed_stable (h : ℕ) (p : PrefixData h) (i : Fin (h-1))
    (hc : continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩))
    (u v : AngleTree) : rootHeadSeed (graftPrefix h p u)=rootHeadSeed (graftPrefix h p v) := by
  simpa only [actualContext_plug_eq_graftPrefix] using actual_prefix_rootHeadSeed_stable h p i hc u v

/-- The recorded port contains the original residual CONTEXT applied to T.
Every other complete saved subtree is fixed at its actual Boolean address. -/
theorem graft_saved_forest (h : ℕ) (p : PrefixData h) (i : Fin (h-1))
    (hc : continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩)) :
    ∃ b r, nativePrefixRecord h p=some (b,r) ∧ r≠.hole ∧
      (∀ T, crop (graftPrefix h p T)=b.fill (r.plug T)) ∧
      (∀ T, blackPayloadAt (crop (graftPrefix h p T)) b.address=some (r.plug T)) ∧
      (∀ a, a≠b.address → ∀ u v,
        blackPayloadAt (crop (graftPrefix h p u)) a=blackPayloadAt (crop (graftPrefix h p v)) a) := by
  simpa only [actualContext_plug_eq_graftPrefix] using actual_prefix_port_record h p i hc

end WP.V5.Brownian.BC.TerminalPortFinite

import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalStability.Observed

/-! Literal conversion of the EXISTING native full prefix context, not a
new random tree/decoder. The two-step numeric test supplies ObservedCut. -/
noncomputable section
namespace WP.V5.Brownian.BC.TerminalStability
open Common WP.V5.Brownian.BC.Geometry ComponentPruning

def toContext : WP.V5.Brownian.BC.PrefixContext → Context :=
  WP.V5.Brownian.BC.PrefixContext.rec .hole
    (fun ab t _ I => .left ab t I) (fun ab t _ I => .right ab t I)

def actualContext (h : ℕ) (p : PrefixData h) : Context := toContext (prefixContext h p)

theorem actualContext_zero (p : PrefixData 0) : actualContext 0 p=.hole := rfl

theorem actualContext_succ (h : ℕ) (p : PrefixData (h+1)) :
    actualContext (h+1) p =
      if (p 0).1 then
        .left (continuationType (p 0),finiteType (p 0))
          (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
          (actualContext h (fun i => p i.succ))
      else
        .right (finiteType (p 0),continuationType (p 0))
          (decode (sideTree (p 0)).1 (sideTree (p 0)).2)
          (actualContext h (fun i => p i.succ)) := by
  cases hb : (p 0).1 <;>
    simp only [actualContext,prefixContext,hb,Bool.false_eq_true,ite_false,ite_true,toContext]

theorem actualContext_ne_hole (h : ℕ) (p : PrefixData (h+1)) : actualContext (h+1) p≠.hole := by
  rw [actualContext_succ]
  split <;> simp

theorem actualContext_incoming (h : ℕ) (p : PrefixData (h+1)) (T : AngleTree) :
    incomingNonobtuse ((actualContext (h+1) p).plug T) ↔
      Real.pi/2≤finiteType (p 0)+continuationType (p 0) := by
  rw [actualContext_succ]
  split <;> change (Real.pi/2≤_+_)↔_
  · rw [add_comm]
  · rfl

theorem observedCut_of_tail (h : ℕ) (p : PrefixData (h+1)) (T : AngleTree)
    (hc : ObservedCut (actualContext h (fun i => p i.succ)) T) :
    ObservedCut (actualContext (h+1) p) T := by
  rw [actualContext_succ]
  split <;> exact Or.inr hc

/-- Exactly the original full-prefix numeric CutPair test, using p_i and
p_(i+1). Fin(h-1) enforces i+2<=h and excludes a fabricated terminal half. -/
theorem actual_prefix_observedCut (h : ℕ) (p : PrefixData h) (i : Fin (h-1)) (T : AngleTree)
    (hc : continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩)) :
    ObservedCut (actualContext h p) T := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    cases h with
    | zero => exact Fin.elim0 i
    | succ m =>
      revert hc
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hc
        rw [actualContext_succ]
        split
        · apply Or.inl
          refine ⟨⟨hc.1,?_⟩,actualContext_ne_hole _ _⟩
          exact (actualContext_incoming _ _ T).mpr hc.2
        · apply Or.inl
          refine ⟨⟨hc.1,?_⟩,actualContext_ne_hole _ _⟩
          exact (actualContext_incoming _ _ T).mpr hc.2
      · intro hc
        apply observedCut_of_tail
        apply ih (fun k => p k.succ) j
        exact hc

/-- Native full-prefix consumption with ARBITRARY real terminal trees.
Every Bool, both split angles and every complete finite sibling are retained. -/
theorem actual_prefix_coloured_stability (h : ℕ) (p : PrefixData h) (i : Fin (h-1))
    (hc : continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
      Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩))
    (u v : AngleTree) :
    eraseBlack (crop ((actualContext h p).plug u))=
      eraseBlack (crop ((actualContext h p).plug v)) :=
  observed_coloured_crop_stable _ u v (actual_prefix_observedCut h p i u hc)

end WP.V5.Brownian.BC.TerminalStability

import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstRecordExact.Frame

/-! Exact first-index dictionary for the already defined observed record.
The detector still reads i+2 steps, not a one-step stopping time. -/
noncomputable section
namespace WP.V5.Brownian.BC.FirstRecordExact
open Common TerminalStability TerminalPort ComponentPruning FirstHalfFactor
open WP.V5.Brownian.BC.Geometry

theorem splitObserved_first (i : ℕ) (p : PrefixData (i+2))
    (hn : NoEarlierCut i (parentPrefix i p))
    (hc : continuationType (parentPrefix i p (Fin.last i))≤Real.pi/2 ∧
      Real.pi/2≤finiteType (firstChildStep i p)+continuationType (firstChildStep i p))
    (T : AngleTree) :
    splitObserved (actualContext (i+2) p) T=
      some (parentFrame i (parentPrefix i p),residualContext i p) := by
  induction i with
  | zero =>
    have hn0 := actualContext_ne_hole 0 (fun j => p j.succ)
    have ht : cutAt (continuationType (p 0))
        ((actualContext 1 (fun j => p j.succ)).plug T) :=
      ⟨hc.1,(actualContext_incoming 0 (fun j => p j.succ) T).mpr hc.2⟩
    rw [actualContext_succ]
    cases hb : (p 0).1 <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · rw [splitObserved_right,ite_eq_left ⟨hn0,ht⟩]
      simp only [parentFrame_zero,extendFrame,parentPrefix,Fin.castSucc_zero,hb,
        Bool.false_eq_true,ite_false]
      rfl
    · rw [splitObserved_left,ite_eq_left ⟨hn0,ht⟩]
      simp only [parentFrame_zero,extendFrame,parentPrefix,Fin.castSucc_zero,hb,
        ite_true]
      rfl
  | succ i ih =>
    let tail : PrefixData (i+2) := fun j => p j.succ
    have hnt : NoEarlierCut i (parentPrefix i tail) := by
      intro j hj
      exact hn (j+1) (by omega)
    have hct : continuationType (parentPrefix i tail (Fin.last i))≤Real.pi/2 ∧
        Real.pi/2≤finiteType (firstChildStep i tail)+continuationType (firstChildStep i tail) := hc
    have ht : ¬cutAt (continuationType (p 0)) ((actualContext (i+2) tail).plug T) := by
      intro h
      exact hn 0 (by omega) ⟨h.1,(actualContext_incoming (i+1) tail T).mp h.2⟩
    rw [actualContext_succ]
    cases hb : (p 0).1 <;> simp only [Bool.false_eq_true,ite_false,ite_true]
    · rw [splitObserved_right,ite_eq_right (fun h => ht h.2),ih tail hnt hct]
      simp only [parentFrame_succ,extendFrame,parentPrefix,Fin.castSucc_zero,hb,
        Bool.false_eq_true,ite_false]
      rfl
    · rw [splitObserved_left,ite_eq_right (fun h => ht h.2),ih tail hnt hct]
      simp only [parentFrame_succ,extendFrame,parentPrefix,Fin.castSucc_zero,hb,
        ite_true]
      rfl

theorem nativePrefixRecord_first (i : ℕ) (p : PrefixData (i+2))
    (hn : NoEarlierCut i (parentPrefix i p))
    (hc : continuationType (parentPrefix i p (Fin.last i))≤Real.pi/2 ∧
      Real.pi/2≤finiteType (firstChildStep i p)+continuationType (firstChildStep i p)) :
    nativePrefixRecord (i+2) p=
      some (parentFrame i (parentPrefix i p),residualContext i p) :=
  splitObserved_first i p hn hc .nil

end WP.V5.Brownian.BC.FirstRecordExact

import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstHalfFactor.Factorization

/-! Split the exact detection window into the cut-parent prefix and the
NEXT complete stored step. The child starts at i+1; no step is erased. -/
noncomputable section
namespace WP.V5.Brownian.BC.FirstHalfFactor
open Common WP.V5.Brownian.BC.Geometry ComponentPruning FirstCut

def parentPrefix (i : ℕ) (p : PrefixData (i+2)) : PrefixData (i+1) := fun j => p j.castSucc

def firstChildStep (i : ℕ) (p : PrefixData (i+2)) : SpineStep := p (Fin.last (i+1))

def fullChild (i : ℕ) (p : PrefixData (i+2)) (T : AngleTree) : AngleTree :=
  graftPrefix 1 (fun _ => firstChildStep i p) T

theorem graft_split_last (i : ℕ) (p : PrefixData (i+2)) (T : AngleTree) :
    graftPrefix (i+2) p T=graftPrefix (i+1) (parentPrefix i p) (fullChild i p T) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [graftPrefix_succ (i+2)]
    conv_rhs => rw [graftPrefix_succ (i+1)]
    cases hb : (p 0).1 <;> simp only [parentPrefix,Fin.castSucc_zero,hb,Bool.false_eq_true,ite_false,ite_true]
    · rw [ih]
      rfl
    · rw [ih]
      rfl

theorem fullChild_incoming (i : ℕ) (p : PrefixData (i+2)) (T : AngleTree) :
    incomingNonobtuse (fullChild i p T) ↔
      Real.pi/2≤finiteType (firstChildStep i p)+continuationType (firstChildStep i p) :=
  graft_incoming 0 (fun _ => firstChildStep i p) T

/-- Every stored Bool, both angles and the COMPLETE sibling in the child
step is the literal original step i+1. Initial theta is not a coordinate. -/
theorem firstChildStep_takePrefix (i : ℕ) (w : Trajectory) :
    firstChildStep i (takePrefix (i+2) w)=w (i+1) := rfl

end WP.V5.Brownian.BC.FirstHalfFactor

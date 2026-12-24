import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineCut.FullStepPair

/-! Literal finite-prefix events; all full side-tree data remain in the
carrier. The observation only reads adjacent continuation types. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.SpineCut
open BC.Common TerminalDictionary

def noCrossings (n h : ℕ) (p : PrefixData h) : Prop :=
  ∀ i : Fin n,∀ hi : 2*i.val+1<h,
    (p ⟨2*i.val,by omega⟩,p ⟨2*i.val+1,hi⟩)∉goodPair

lemma measurableSet_noCrossings (n h : ℕ) : MeasurableSet {p : PrefixData h | noCrossings n h p} := by
  simp only [noCrossings,ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro hi
  have h0 : Measurable (fun p : PrefixData h=>p (⟨2*i.val,by omega⟩ : Fin h)) := measurable_pi_apply _
  have h1 : Measurable (fun p : PrefixData h=>p (⟨2*i.val+1,hi⟩ : Fin h)) := measurable_pi_apply _
  exact measurableSet_goodPair.compl.preimage (h0.prodMk h1)

lemma cons2_get (h : ℕ) (s t : SpineStep) (p : PrefixData h) (i : ℕ) (hi : i<h) :
    (Fin.cons s (Fin.cons t p) : PrefixData (h+2)) ⟨i+2,by omega⟩=p ⟨i,hi⟩ := by
  have he : (⟨i+2,by omega⟩ : Fin (h+2))=(⟨i,hi⟩ : Fin h).succ.succ := rfl
  rw [he,Fin.cons_succ,Fin.cons_succ]

lemma cons2_mul_get (h : ℕ) (s t : SpineStep) (p : PrefixData h) (i : ℕ)
    (hi : 2*i+1<h) :
    (Fin.cons s (Fin.cons t p) : PrefixData (h+2)) ⟨2*(i+1),by omega⟩=p ⟨2*i,by omega⟩ ∧
    (Fin.cons s (Fin.cons t p) : PrefixData (h+2)) ⟨2*(i+1)+1,by omega⟩=p ⟨2*i+1,hi⟩ := by
  constructor
  · convert cons2_get h s t p (2*i) (by omega) using 1
  · convert cons2_get h s t p (2*i+1) hi using 1

lemma noCrossings_cons2 (n h : ℕ) (s t : SpineStep) (p : PrefixData h) :
    noCrossings (n+1) (h+2) (Fin.cons s (Fin.cons t p)) ↔
      (s,t)∉goodPair ∧ noCrossings n h p := by
  constructor
  · intro hn
    constructor
    · have hh:=hn (⟨0,Nat.zero_lt_succ n⟩ : Fin (n+1)) (by change 2*0+1<h+2;omega)
      change (s,t)∉goodPair at hh
      exact hh
    · intro i hi
      have hh:=hn i.succ (by dsimp;omega)
      have he:=cons2_mul_get h s t p i.val hi
      simpa only [Fin.val_succ,he.1,he.2] using hh
  · rintro ⟨hs,hn⟩ i
    refine Fin.cases ?_ (fun j=>?_) i
    · intro hi
      exact hs
    · intro hi
      have hj : 2*j.val+1<h := by dsimp at hi;omega
      have he:=cons2_mul_get h s t p j.val hj
      simpa only [Fin.val_succ,he.1,he.2] using hn j hj

end WP.V5.Brownian.SpineCut

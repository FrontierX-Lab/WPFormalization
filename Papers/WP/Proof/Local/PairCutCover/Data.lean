import Papers.WP.Proof.Local.RootedCutCover.OrbitEncoding
import Papers.WP.Proof.Combinatorics.CarrierCut.Edges

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace WP.V5.Stage1.PairCutCover
open WP.External WP.Critical
open scoped Classical BigOperators

/-- Two ORDERED distinct original cut roots, each with the original cap.
Every physical edge meets the root set; loops and seams are both retained. -/
def Eligible {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ)
    (roots : Fin 2→Fin D.components) : Prop :=
  Function.Injective roots ∧
  (∀i,2*D.genus (roots i)+D.boundaryCount (roots i)≤M+2) ∧
  ∀e : Fin r,∃b : Fin 2,∃i : Fin 2,D.edgeVertex (e,b)=roots i

/-- Finite normal data only, independent of ambient genus/cusp count. -/
abbrev PairTemplate (r M : ℕ) :=
  Σq : Fin (2*(M+2)+2),(Fin r×Fin 2→Fin q.val) ×
    (Fin 2→Fin q.val) × (Fin 2→Fin (M+3)) × (Fin 2→Fin (M+3))

namespace PairTemplate
variable {r M : ℕ}
def vertices (t : PairTemplate r M) : ℕ :=t.1.val
def skeleton (t : PairTemplate r M) : CutSkeleton r t.vertices :=⟨t.2.1⟩
def roots (t : PairTemplate r M) : Fin 2→Fin t.vertices :=t.2.2.1
def genus (t : PairTemplate r M) (i : Fin 2) : ℕ :=(t.2.2.2.1 i).val
def cusps (t : PairTemplate r M) (i : Fin 2) : ℕ :=(t.2.2.2.2 i).val

/-- Source combinatorial conditions, containing no estimate/model fields. -/
def Valid (t : PairTemplate r M) : Prop :=
  t.skeleton.Connected ∧ Function.Injective t.roots ∧
  (∀e : Fin r,∃b : Fin 2,∃i : Fin 2,t.skeleton.edgeVertex (e,b)=t.roots i) ∧
  (∀i,WP.Stable (t.genus i) (t.skeleton.degree (t.roots i)+t.cusps i)) ∧
  ∀i,2*t.genus i+(t.skeleton.degree (t.roots i)+t.cusps i)≤M+2
end PairTemplate
end WP.V5.Stage1.PairCutCover

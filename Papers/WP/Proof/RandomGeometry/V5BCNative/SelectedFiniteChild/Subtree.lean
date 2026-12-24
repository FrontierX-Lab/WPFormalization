import Papers.WP.Proof.RandomGeometry.V5BCNative.NativePortPayload.Survivor

/-! Literal selected finite child, including the real remaining terminal.
The initial angle remains external and no replacement tail is sampled. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedFiniteChild
open Common FirstCut HeadBlob VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- Every observed source-spine vertex carries exactly its remaining
finite graft window, for all terminal trees and including depth zero. -/
theorem graftPrefix_spine_subtree (w : Spine 0) (i h k : ℕ) (hk : k≤h) (T : AngleTree) :
    treeAfter (graftPrefix h (stepWindow w i h) T) (directionWindow w i k)=
      some (graftPrefix (h-k) (stepWindow w (i+k) (h-k)) T) := by
  induction k generalizing i h with
  | zero => simp only [directionWindow,List.ofFn_zero,treeAfter,List.foldl_nil,Nat.sub_zero,Nat.add_zero]
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h =>
      have heindex : i+(k+1)=(i+1)+k := by omega
      rw [directionWindow_succ,graftPrefix_succ,stepWindow_tail,heindex]
      have he0 : stepWindow w i (h+1) 0=w.val i := by simp [stepWindow]
      rw [he0]
      have hsub : h+1-(k+1)=h-k := by omega
      rw [hsub]
      have hh := ih (i+1) h (by omega)
      cases hb : (w.val i).1 <;>
        simpa [treeAfter,List.foldl_cons,treeChild,spineAngles,hb] using hh

end WP.V5.Brownian.BC.SelectedFiniteChild

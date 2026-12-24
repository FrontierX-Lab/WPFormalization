import Papers.WP.Proof.Local.TwoRootAllocations.Actual
import Papers.WP.Proof.Local.TwoRootMatchingIndex.Objects

/-! Rearrange the ACTUAL complete normal joint code into its independent
allocation data, one physical edge order and a complete rooted matching fibre. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointCodeFibres
open WP.External WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.PairAllocation WP.V5.Stage1.RootedMatchingIndex
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components)
  (p : SlotPattern (k1+k2))

/-- BOTH-direction source-code equivalence. Normalization constraints are
moved to their original finite data; no isomorphism or loop choice is lost. -/
def sourceAllocationMatchingEquiv : NormalMatching D c d p≃
    (Σa : {gen : Fin (Fintype.card (Vertex p))→ℕ // gen (root p)=D.genus c+D.genus d}×CuspData (n:=n) (root p),
      Σe : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
        RootedMatching D (nominalTwoCut p a.1.val a.2.1 e (D.genus c) (D.genus d) a.2.2.val)
          (fun i : Fin 2=>if i=0 then c else d) (selectedRoots p)) where
  toFun M:=by
    rcases M with ⟨gen,sigma,e,col,I,h0,h1,hg,hc⟩
    refine ⟨(⟨gen,hg⟩,⟨sigma,⟨col,hc⟩⟩),e,I,?_⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
  invFun y:=by
    rcases y with ⟨⟨⟨gen,hg⟩,⟨sigma,⟨col,hc⟩⟩⟩,e,I,hI⟩
    exact ⟨gen,sigma,e,col,I,hI 0,hI 1,hg,hc⟩
  left_inv:=by rintro ⟨gen,sigma,e,col,I,h0,h1,hg,hc⟩;rfl
  right_inv:=by rintro ⟨⟨⟨gen,hg⟩,⟨sigma,⟨col,hc⟩⟩⟩,e,I,hI⟩;rfl

end WP.V5.Stage1.JointCodeFibres

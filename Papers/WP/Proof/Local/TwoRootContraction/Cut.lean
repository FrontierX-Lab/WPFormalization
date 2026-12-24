import Papers.WP.Proof.Local.TwoRootContraction.Vertices
import Papers.WP.Proof.Local.CutSlot.Definitions

/-! Auxiliary finite cut contraction. Every edge, germ and cusp label stays
literal. This is NOT a geometric gluing or a new WP disintegration model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace WP.V5.Stage1.TwoRootContraction
open WP.External WP.V5.Local.CutSlot
variable {n r : ℕ} (D : MulticurveCutData n r)
  (c d : Fin D.components) (hcd : c≠d)

def contractVertex (v : Fin D.components) : Fin (D.components-1):=
  retainedEnum d (collapse c d hcd v)

def contractedRoot : Fin (D.components-1):=retainedEnum d ⟨c,hcd⟩

/-- The actual two selected genera are retained additively as AUXILIARY
root data. All other individual genera, all cusp labels and ALL original
physical halfedges are retained. This auxiliary cut has one fewer vertex. -/
def contractedCut : MulticurveCutData n r where
  components:=D.components-1
  genus:=fun v=>if ((retainedEnum d).symm v).val=c then D.genus c+D.genus d
    else D.genus ((retainedEnum d).symm v).val
  cuspVertex:=fun i=>contractVertex D c d hcd (D.cuspVertex i)
  edgeVertex:=fun e=>contractVertex D c d hcd (D.edgeVertex e)

@[simp] theorem contractVertex_left : contractVertex D c d hcd c=contractedRoot D c d hcd:=by
  simp [contractVertex,contractedRoot]

@[simp] theorem contractVertex_right : contractVertex D c d hcd d=contractedRoot D c d hcd:=by
  simp [contractVertex,contractedRoot]

/-- Exactly both original roots become the auxiliary root. Every exterior
vertex remains distinct, and every original halfedge/cusp index is unchanged. -/
theorem contractVertex_eq_root_iff (v : Fin D.components) :
    contractVertex D c d hcd v=contractedRoot D c d hcd ↔ v=c ∨ v=d:=by
  exact (retainedEnum d).injective.eq_iff.trans (collapse_eq_root_iff c d hcd v)

@[simp] theorem contractedCut_edgeVertex (e : Fin r×Fin 2) :
    (contractedCut D c d hcd).edgeVertex e=contractVertex D c d hcd (D.edgeVertex e):=rfl

@[simp] theorem contractedCut_cuspVertex (i : Fin n) :
    (contractedCut D c d hcd).cuspVertex i=contractVertex D c d hcd (D.cuspVertex i):=rfl

@[simp] theorem contractedCut_root_genus :
    (contractedCut D c d hcd).genus (contractedRoot D c d hcd)=D.genus c+D.genus d:=by
  simp [contractedCut,contractedRoot]

/-- Full original exterior genus, not just its sum, is preserved. -/
theorem contractedCut_other_genus (v : RetainedVertex d) (hv : v.val≠c) :
    (contractedCut D c d hcd).genus (retainedEnum d v)=D.genus v.val:=by
  simp [contractedCut,hv]

end WP.V5.Stage1.TwoRootContraction

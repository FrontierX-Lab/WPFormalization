import Papers.WP.Proof.Local.TwoRootSplitFunctor.Isomorphism
import Papers.WP.Proof.Local.SlotMatching.RootSides

/-! Independent source-pattern two-root decoder. Root colours are given by
the two original ordered slot blocks; every root cusp keeps its own colour. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoRootNominal
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.CutEdgeReindex WP.V5.SlotMatching WP.V5.Stage1.TwoRootSplit
variable {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
  (gen : Fin (Fintype.card (Vertex p))→ℕ)
  (cusps : Fin n→Fin (Fintype.card (Vertex p)))
  (e : Fin r≃Fin (Fintype.card p.Edge))

def nominalCut : MulticurveCutData n r:=edgePullback ((skeleton p).cutData gen cusps) e

def nominalLab : Fin (k1+k2)≃CarrierSide (nominalCut p gen cusps e) (root p):=
  (labData p gen cusps).trans (edgeSideEquiv ((skeleton p).cutData gen cusps) e (root p)).symm

/-- A shared seam retains its independent endpoint colours, determined by
its slot names rather than a desired equality to an original descriptor. -/
def nominalSideColour (q : CarrierSide (nominalCut p gen cusps e) (root p)) : Fin 2:=
  if ((nominalLab p gen cusps e).symm q).val<k1 then 0 else 1

/-- A genuine independent two-root descriptor. No original D or matching
is an argument of this decoder. Root cusp colours remain label-by-label. -/
def nominalTwoCut (h0 h1 : ℕ) (cuspColour : Fin n→Fin 2) : MulticurveCutData n r:=
  splitRoot (nominalCut p gen cusps e) (root p) h0 h1
    (nominalSideColour p gen cusps e) (fun i=>cuspColour i.val)

@[simp] theorem nominalSideColour_lab (i : Fin (k1+k2)) :
    nominalSideColour p gen cusps e (nominalLab p gen cusps e i)=
      if i.val<k1 then 0 else 1:=by simp [nominalSideColour]

end WP.V5.Stage1.TwoRootNominal

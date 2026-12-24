import Papers.WP.Proof.Local.TwoRootSplit.Vertices
import Papers.WP.Proof.Local.CutSlot.Definitions

/-! Splitting a finite root uses ordinary finite halfside/cusp colours,
not any desired reconstruction, measure, bound or fibre-result field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace WP.V5.Stage1.TwoRootSplit
open WP.External WP.V5.Local.CutSlot
variable {n r : ℕ} (E : MulticurveCutData n r) (w : Fin E.components)
  (h0 h1 : ℕ) (sideColour : CarrierSide E w→Fin 2)
  (cuspColour : {i : Fin n // E.cuspVertex i=w}→Fin 2)

/-- A genuine TWO-root finite descriptor. The new root is last. Every
original edge and every original cusp label index stays unchanged. -/
def splitRoot : MulticurveCutData n r where
  components:=E.components+1
  genus:=Fin.lastCases h1 (fun v=>if v=w then h0 else E.genus v)
  cuspVertex:=fun i=>if hi : E.cuspVertex i=w then
    if cuspColour ⟨i,hi⟩=0 then Fin.castSucc w else Fin.last E.components
    else Fin.castSucc (E.cuspVertex i)
  edgeVertex:=fun e=>if he : E.edgeVertex e=w then
    if sideColour ⟨e,he⟩=0 then Fin.castSucc w else Fin.last E.components
    else Fin.castSucc (E.edgeVertex e)

@[simp] theorem splitRoot_first_genus :
    (splitRoot E w h0 h1 sideColour cuspColour).genus (Fin.castSucc w)=h0:=by simp [splitRoot]

@[simp] theorem splitRoot_second_genus :
    (splitRoot E w h0 h1 sideColour cuspColour).genus (Fin.last E.components)=h1:=by simp [splitRoot]

/-- Every original exterior genus is retained individually. -/
theorem splitRoot_other_genus (v : Fin E.components) (hv : v≠w) :
    (splitRoot E w h0 h1 sideColour cuspColour).genus (Fin.castSucc v)=E.genus v:=by simp [splitRoot,hv]

/-- Root cusp colour really specifies an original LABEL's root, not only
its contribution to the sum of the two cusp counts. -/
theorem splitRoot_cusp_first (i : Fin n) (hi : E.cuspVertex i=w) (hcol : cuspColour ⟨i,hi⟩=0) :
    (splitRoot E w h0 h1 sideColour cuspColour).cuspVertex i=Fin.castSucc w:=by simp [splitRoot,hi,hcol]

theorem splitRoot_cusp_second (i : Fin n) (hi : E.cuspVertex i=w) (hcol : cuspColour ⟨i,hi⟩=1) :
    (splitRoot E w h0 h1 sideColour cuspColour).cuspVertex i=Fin.last E.components:=by simp [splitRoot,hi,hcol]

theorem splitRoot_cusp_other (i : Fin n) (hi : E.cuspVertex i≠w) :
    (splitRoot E w h0 h1 sideColour cuspColour).cuspVertex i=Fin.castSucc (E.cuspVertex i):=by simp [splitRoot,hi]

/-- A shared seam is restored by the distinct endpoint colours, while
retaining its SAME original edge index and TWO original physical germs. -/
theorem splitRoot_edge_first (e : Fin r×Fin 2) (he : E.edgeVertex e=w) (hcol : sideColour ⟨e,he⟩=0) :
    (splitRoot E w h0 h1 sideColour cuspColour).edgeVertex e=Fin.castSucc w:=by simp [splitRoot,he,hcol]

theorem splitRoot_edge_second (e : Fin r×Fin 2) (he : E.edgeVertex e=w) (hcol : sideColour ⟨e,he⟩=1) :
    (splitRoot E w h0 h1 sideColour cuspColour).edgeVertex e=Fin.last E.components:=by simp [splitRoot,he,hcol]

theorem splitRoot_edge_other (e : Fin r×Fin 2) (he : E.edgeVertex e≠w) :
    (splitRoot E w h0 h1 sideColour cuspColour).edgeVertex e=Fin.castSucc (E.edgeVertex e):=by simp [splitRoot,he]

end WP.V5.Stage1.TwoRootSplit

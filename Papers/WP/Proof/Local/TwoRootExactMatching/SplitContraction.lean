import Papers.WP.Proof.Local.TwoRootExactMatching.ContractionFunctor

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatchingExact
open WP.External WP.V5.Local.CutSlot
open WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.TwoRootSplit
variable {n r:ℕ}(E:MulticurveCutData n r)(w:Fin E.components)(h0 h1:ℕ)
 (s:CarrierSide E w→Fin 2)(cc:{i:Fin n//E.cuspVertex i=w}→Fin 2)

/-- The genuine old vertices embed in the second-root-deleted descriptor. -/
def splitContractVertexEquiv:Fin E.components≃Fin ((E.components+1)-1):=
  (finSuccAboveEquiv (Fin.last E.components)).trans (retainedEnum (Fin.last E.components))

theorem splitContractVertexEquiv_apply (v:Fin E.components):
    splitContractVertexEquiv E v=retainedEnum (Fin.last E.components)
      ⟨Fin.castSucc v,ne_of_lt (Fin.castSucc_lt_last v)⟩ := by
  simp only [splitContractVertexEquiv,Equiv.trans_apply,finSuccAboveEquiv_apply,Fin.succAbove_last]

local notation "F"=>splitRoot E w h0 h1 s cc
local notation "a"=>Fin.castSucc w
local notation "b"=>Fin.last E.components
local notation "hne"=>ne_of_lt (Fin.castSucc_lt_last w)

theorem contract_split_castSucc (v:Fin E.components):
    contractVertex F a b hne (Fin.castSucc v)=splitContractVertexEquiv E v := by
  rw [splitContractVertexEquiv_apply]
  simp only [contractVertex,collapse,dite_eq_right (ne_of_lt (Fin.castSucc_lt_last v))]
  rfl

theorem contract_split_root:
    contractedRoot F a b hne=splitContractVertexEquiv E w := by
  rw [splitContractVertexEquiv_apply]
  rfl

theorem contract_split_last:
    contractVertex F a b hne b=splitContractVertexEquiv E w := by
  rw [contractVertex_right,contract_split_root]

variable (hGen:E.genus w=h0+h1)
include hGen in
theorem contract_split_genus (v:Fin E.components):
    (contractedCut F a b hne).genus (splitContractVertexEquiv E v)=E.genus v := by
  rw [splitContractVertexEquiv_apply]
  change (if ((retainedEnum b).symm (retainedEnum b
      ⟨Fin.castSucc v,ne_of_lt (Fin.castSucc_lt_last v)⟩)).val=a
    then (F).genus a+(F).genus b
    else (F).genus ((retainedEnum b).symm (retainedEnum b
      ⟨Fin.castSucc v,ne_of_lt (Fin.castSucc_lt_last v)⟩)).val)=_
  rw [Equiv.symm_apply_apply]
  by_cases hv:v=w
  · subst v
    simp only [ite_true,splitRoot_first_genus,splitRoot_second_genus,hGen]
  · have hn:Fin.castSucc v≠a:=fun h=>hv (Fin.castSucc_injective _ h)
    simp only [ite_eq_right hn,splitRoot_other_genus E w h0 h1 s cc v hv]

theorem contract_split_cusp (i:Fin n):
    splitContractVertexEquiv E (E.cuspVertex i)=(contractedCut F a b hne).cuspVertex i := by
  change _=contractVertex F a b hne ((F).cuspVertex i)
  by_cases hi:E.cuspVertex i=w
  · by_cases hz:cc ⟨i,hi⟩=0
    · rw [splitRoot_cusp_first E w h0 h1 s cc i hi hz,contract_split_castSucc,hi]
    · have hc1:cc ⟨i,hi⟩=1:=by
        apply Fin.ext
        have hlt:(cc ⟨i,hi⟩).val<2:=(cc ⟨i,hi⟩).isLt
        have hn:(cc ⟨i,hi⟩).val≠0:=fun h=>hz (Fin.ext h)
        omega
      rw [splitRoot_cusp_second E w h0 h1 s cc i hi hc1,contract_split_last,hi]
  · rw [splitRoot_cusp_other E w h0 h1 s cc i hi,contract_split_castSucc]

theorem contract_split_edge (q:Fin r×Fin 2):
    splitContractVertexEquiv E (E.edgeVertex q)=(contractedCut F a b hne).edgeVertex q := by
  change _=contractVertex F a b hne ((F).edgeVertex q)
  by_cases hi:E.edgeVertex q=w
  · by_cases hz:s ⟨q,hi⟩=0
    · rw [splitRoot_edge_first E w h0 h1 s cc q hi hz,contract_split_castSucc,hi]
    · have hc1:s ⟨q,hi⟩=1:=by
        apply Fin.ext
        have hlt:(s ⟨q,hi⟩).val<2:=(s ⟨q,hi⟩).isLt
        have hn:(s ⟨q,hi⟩).val≠0:=fun h=>hz (Fin.ext h)
        omega
      rw [splitRoot_edge_second E w h0 h1 s cc q hi hc1,contract_split_last,hi]
  · rw [splitRoot_edge_other E w h0 h1 s cc q hi,contract_split_castSucc]

/-- Splitting then contracting returns the WHOLE original descriptor:
all outside genera, each cusp label and every oriented physical halfedge. -/
def splitContractIsomorphism:E.Isomorphism (contractedCut F a b hne) where
  vertexEquiv:=splitContractVertexEquiv E
  flip:=fun _=>false
  genus_eq:=contract_split_genus E w h0 h1 s cc hGen
  cusp_eq:=contract_split_cusp E w h0 h1 s cc
  edge_eq e j:=by
    change splitContractVertexEquiv E (E.edgeVertex (e,j))=(contractedCut F a b hne).edgeVertex (e,j)
    exact contract_split_edge E w h0 h1 s cc (e,j)

end WP.V5.Stage1.JointMatchingExact

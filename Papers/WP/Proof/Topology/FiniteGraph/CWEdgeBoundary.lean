import Papers.WP.Proof.Topology.FiniteGraph.CWEdgeHomotopy
import Papers.WP.Proof.Topology.FiniteGraph.PathClassAlgebra

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1
variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

/-- The whole edge between either ordered pair of its endpoints. -/
def edgeConnector (e : Edge (X := X)) (b c : Bool) :
    Path (vertexPoint (armVertex e b)) (vertexPoint (armVertex e c)) :=
  ((edgePath e).subpath (armParameter b 0) (armParameter c 0)).cast
    (armMap_zero e b).symm (armMap_zero e c).symm

lemma edgeConnector_same (e : Edge (X := X)) (b : Bool) :
    edgeConnector e b b = Path.refl (vertexPoint (armVertex e b)) := by
  ext s
  change edgePath e (Icc.convexComb (armParameter b 0) (armParameter b 0) s) = _
  have hc : Icc.convexComb (armParameter b 0) (armParameter b 0) s = armParameter b 0 := by
    apply Subtype.ext
    simp only [Icc.coe_convexComb]
    ring
  rw [hc]
  exact armMap_zero e b

lemma armParameter_false_zero : armParameter false 0 = 0 := by ext; simp [armParameter]
lemma armParameter_true_zero : armParameter true 0 = 1 := by ext; simp [armParameter]

lemma edgeConnector_forward (e : Edge (X := X)) : edgeConnector e false true = orientedEdgePath e := by
  ext s
  change edgePath e (Icc.convexComb (armParameter false 0) (armParameter true 0) s) = edgePath e s
  congr 1
  apply Subtype.ext
  simp [armParameter,Icc.coe_convexComb]

lemma edgeConnector_reverse (e : Edge (X := X)) :
    edgeConnector e true false = (orientedEdgePath e).symm := by
  ext s
  change edgePath e (Icc.convexComb (armParameter true 0) (armParameter false 0) s) = edgePath e (unitInterval.symm s)
  congr 1
  apply Subtype.ext
  simp [armParameter,Icc.coe_convexComb,unitInterval.coe_symm_eq]

variable [PreconnectedSpace X]

def endpointSpoke (x : X) (e : Edge (X := X)) (b : Bool) :
    Path x (edgePath e (armParameter b 0)) :=
  (vertexPath x (armVertex e b)).cast rfl (armMap_zero e b)

lemma armRoute_spoke_eq (x : X) (e : Edge (X := X)) (b : Bool) (t : unitInterval) :
    (PointRoute.arm e b t rfl).spoke (x := x) =
      (endpointSpoke x e b).trans ((edgePath e).subpath (armParameter b 0) (armParameter b t)) := by
  change (vertexPath x (armVertex e b)).trans (armPrefix e b t) = _
  rw [armPrefix_eq_subpath]
  rfl

def boundaryLoop (x : X) (e : Edge (X := X)) (b c : Bool) : FundamentalGroup X x :=
  Path.Homotopic.Quotient.mk ((vertexPath x (armVertex e b)).trans
    ((edgeConnector e b c).trans (vertexPath x (armVertex e c)).symm))

lemma boundaryLoop_raw (x : X) (e : Edge (X := X)) (b c : Bool) :
    boundaryLoop x e b c =
      (Path.Homotopic.Quotient.mk (endpointSpoke x e b)).trans
        ((Path.Homotopic.Quotient.mk ((edgePath e).subpath (armParameter b 0) (armParameter c 0))).trans
          (Path.Homotopic.Quotient.mk (endpointSpoke x e c)).symm) := by
  apply congrArg Path.Homotopic.Quotient.mk
  ext s
  simp only [Path.trans_apply,endpointSpoke,edgeConnector,Path.cast_coe]
  split_ifs <;> rfl

lemma boundaryLoop_same (x : X) (e : Edge (X := X)) (b : Bool) : boundaryLoop x e b b = 1 := by
  unfold boundaryLoop
  rw [edgeConnector_same]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm]
  rfl

lemma boundaryLoop_forward (x : X) (e : Edge (X := X)) : boundaryLoop x e false true = edgeGenerator x e := by
  unfold boundaryLoop
  rw [edgeConnector_forward]
  rfl

lemma boundaryLoop_reverse (x : X) (e : Edge (X := X)) :
    boundaryLoop x e true false = (edgeGenerator x e)⁻¹ := by
  unfold boundaryLoop edgeGenerator basedEdgeLoop
  rw [edgeConnector_reverse]
  change (Path.Homotopic.Quotient.mk (vertexPath x (rightVertex e))).trans
    ((Path.Homotopic.Quotient.mk (orientedEdgePath e)).symm.trans
      (Path.Homotopic.Quotient.mk (vertexPath x (leftVertex e))).symm) =
    ((Path.Homotopic.Quotient.mk (vertexPath x (leftVertex e))).trans
      ((Path.Homotopic.Quotient.mk (orientedEdgePath e)).trans
        (Path.Homotopic.Quotient.mk (vertexPath x (rightVertex e))).symm)).symm
  rw [PathClassAlgebra.symm_trans_eq,PathClassAlgebra.symm_trans_eq]
  simp only [← Path.Homotopic.Quotient.mk_symm,Path.symm_symm,Path.Homotopic.Quotient.trans_assoc]

lemma boundaryLoop_mem [CWComplex.Finite (univ : Set X)] (x : X)
    (e : Edge (X := X)) (b c : Bool) :
    boundaryLoop x e b c ∈ Subgroup.closure (candidateGenerators x : Set (FundamentalGroup X x)) := by
  have he : edgeGenerator x e ∈ Subgroup.closure (candidateGenerators x : Set (FundamentalGroup X x)) := by
    apply Subgroup.subset_closure
    rw [coe_candidateGenerators]
    exact mem_range_self e
  cases b <;> cases c
  · rw [boundaryLoop_same]; exact Subgroup.one_mem _
  · rw [boundaryLoop_forward]; exact he
  · rw [boundaryLoop_reverse]; exact Subgroup.inv_mem _ he
  · rw [boundaryLoop_same]; exact Subgroup.one_mem _

end WP.Topology.FiniteGraphPI1

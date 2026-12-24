import Papers.WP.Proof.Topology.FiniteGraph.CWEdgeBoundary
import Papers.WP.Proof.Topology.FiniteGraph.CWStarGeneration

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1
variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]
  [PreconnectedSpace X]

lemma arm_spokes_close_eq_boundary
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (x : X) (e : Edge (X := X))
    (b c : Bool) (s t : unitInterval) (hs : 0 < s) (ht : 0 < t)
    (γ : Path (armMap e b s) (armMap e c t)) (hγ : range γ ⊆ openCell 1 e) :
    (Path.Homotopic.Quotient.mk ((PointRoute.arm e b s rfl).spoke (x := x))).trans
      ((Path.Homotopic.Quotient.mk γ).trans
        (Path.Homotopic.Quotient.mk ((PointRoute.arm e c t rfl).spoke (x := x))).symm) =
      boundaryLoop x e b c := by
  have hhom := path_homotopic_edge_subpath hhigh e (armParameter b s) (armParameter c t)
    (armParameter_mem_Ioo_of_pos b s hs) (armParameter_mem_Ioo_of_pos c t ht) γ hγ
  have he := Path.Homotopic.Quotient.eq.mpr hhom
  erw [armRoute_spoke_eq,armRoute_spoke_eq,he,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans,boundaryLoop_raw]
  exact PathClassAlgebra.close_subpaths (edgePath e) (armParameter b 0) (armParameter c 0)
    (armParameter b s) (armParameter c t) _ _

/-- Every path inside an actual open one-cell closes to one of the existing edge
generators, its inverse, or the identity under the actual geometric spokes. -/
theorem geometricSpokes_close_edge_mem [CWComplex.Finite (univ : Set X)]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (x : X)
    (e : Edge (X := X)) {a b : X} (γ : Path a b) (hγ : range γ ⊆ openCell 1 e) :
    LocalPathGeneration.closeClass (geometricSpokes hhigh x) (Path.Homotopic.Quotient.mk γ) ∈
      Subgroup.closure (candidateGenerators x : Set (FundamentalGroup X x)) := by
  have ha : a ∈ openCell 1 e := hγ ⟨0,γ.source⟩
  have hb : b ∈ openCell 1 e := hγ ⟨1,γ.target⟩
  obtain ⟨side,s,hs,hr,hpos⟩ := (chosenRoute hhigh a).eq_arm_of_mem_openEdge e ha
  obtain ⟨side',t,ht,hr',hpos'⟩ := (chosenRoute hhigh b).eq_arm_of_mem_openEdge e hb
  subst a
  subst b
  unfold LocalPathGeneration.closeClass geometricSpokes
  rw [hr,hr',arm_spokes_close_eq_boundary hhigh x e side side' s t hpos hpos' γ hγ]
  exact boundaryLoop_mem x e side side'

end WP.Topology.FiniteGraphPI1

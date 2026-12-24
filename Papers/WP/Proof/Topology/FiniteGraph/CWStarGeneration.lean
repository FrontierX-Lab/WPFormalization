import Papers.WP.Proof.Topology.FiniteGraph.CWSpokes
import Papers.WP.Proof.Topology.FiniteGraph.LocalPathGeneration
import Math.Topology.FiniteGraph.SubsetPathHomotopy

noncomputable section
open Set Metric Topology
open RelCWComplex

namespace WP.Topology.FiniteGraphPI1

variable {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)] [T2Space X]

def PointRoute.starLeg {y : X} (r : PointRoute y)
    (v : Vertex (X := X)) (hy : y ∈ vertexStar v) : Path (vertexPoint v) y :=
  r.leg.cast (congrArg vertexPoint (r.vertexOf_eq_of_mem_star v hy)).symm rfl

lemma PointRoute.starLeg_range_subset {y : X} (r : PointRoute y)
    (v : Vertex (X := X)) (hy : y ∈ vertexStar v) : range (r.starLeg v hy) ⊆ vertexStar v :=
  r.leg_range_subset_star v hy

lemma PointRoute.spoke_eq_starLeg [PreconnectedSpace X] {x y : X} (r : PointRoute y)
    (v : Vertex (X := X)) (hy : y ∈ vertexStar v) :
    r.spoke (x := x) = (vertexPath x v).trans (r.starLeg v hy) := by
  have hv := r.vertexOf_eq_of_mem_star v hy
  subst v
  rfl

lemma range_trans_subset {a b c : X} (γ : Path a b) (δ : Path b c) {S : Set X}
    (hγ : range γ ⊆ S) (hδ : range δ ⊆ S) : range (γ.trans δ) ⊆ S := by
  rintro z ⟨t,rfl⟩
  rw [Path.trans_apply]
  split_ifs
  · exact hγ (mem_range_self _)
  · exact hδ (mem_range_self _)

/-- Every path inside a vertex star closes trivially under the actual chosen
geometric spokes; the contraction is proved, not an interface hypothesis. -/
theorem geometricSpokes_close_star [CWComplex.Finite (univ : Set X)] [PreconnectedSpace X]
    (hhigh : ∀ n : ℕ, 2 ≤ n → IsEmpty (cell (univ : Set X) n)) (x : X)
    (v : Vertex (X := X)) {a b : X} (γ : Path a b) (hγ : range γ ⊆ vertexStar v) :
    LocalPathGeneration.closeClass (geometricSpokes hhigh x) (Path.Homotopic.Quotient.mk γ) = 1 := by
  letI := contractible_vertexStar hhigh v
  have ha : a ∈ vertexStar v := hγ ⟨0,γ.source⟩
  have hb : b ∈ vertexStar v := hγ ⟨1,γ.target⟩
  let ra := chosenRoute hhigh a
  let rb := chosenRoute hhigh b
  let α := ra.starLeg v ha
  let β := rb.starLeg v hb
  have hα : range α ⊆ vertexStar v := ra.starLeg_range_subset v ha
  have hβ : range β ⊆ vertexStar v := rb.starLeg_range_subset v hb
  have hhom := SubsetPathHomotopy.homotopic_of_range_subset (α.trans γ) β
    (range_trans_subset α γ hα hγ) hβ
  have he : (Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk γ) =
      Path.Homotopic.Quotient.mk β := Path.Homotopic.Quotient.eq.mpr hhom
  unfold LocalPathGeneration.closeClass
  change (Path.Homotopic.Quotient.mk (ra.spoke (x := x))).trans
    ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk (rb.spoke (x := x))).symm) = (1 : FundamentalGroup X x)
  rw [ra.spoke_eq_starLeg v ha,rb.spoke_eq_starLeg v hb]
  simp only [Path.Homotopic.Quotient.mk_trans]
  rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc
    (Path.Homotopic.Quotient.mk α) (Path.Homotopic.Quotient.mk γ),he,
    ← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm]
  rfl

end WP.Topology.FiniteGraphPI1

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPolygonEdge

/-! All oriented edge classes telescope around the source disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FundamentalGroup Set
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Topology.CanonicalOrientableBoundary

open SurfaceCellComplex NormalForm
open WP.Topology.PartialMatchingClassification
open _root_.Topology UniformMatching

variable {p b : ℕ} {v : Quot (OrientableRel p b)}
local notation "X₀" => Quot (OrientableRel p b)
local notation "C₀" => Corner p b
local notation "D₀" => Complex.ClosedUnitDisc

theorem disc_contractible : ContractibleSpace Complex.ClosedUnitDisc :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩

def liftedEdge (i : C₀) :
    Path ((matching p b).arc i 0) ((matching p b).arc (next i) 0) :=
  ⟨⟨(matching p b).arc i, continuous_arc (matching p b) i⟩, rfl, by
    rw [next_eq_finRotate]
    exact arc_join (matching p b) i⟩

def projectedEdge (i : C₀) : Path (cornerPoint p b i) (cornerPoint p b (next i)) :=
  (liftedEdge i).map (continuous_quot_mk (r := OrientableRel p b))

theorem all_edge_product (r : ∀ y, Path v y) :
    ∏ i : C₀, edgeClass r (projectedEdge i) = 1 := by
  let _ := disc_contractible
  let q : C(D₀, X₀) := ⟨Quot.mk _, continuous_quot_mk⟩
  let w : D₀ := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let P (i : C₀) := PathConnectedSpace.somePath w ((matching p b).arc i 0)
  let W (i : C₀) := edgeClass r ((P i).map q.continuous)
  have he (i : C₀) : edgeClass r (projectedEdge i) = (W i)⁻¹ * W (next i) := by
    have hd := (SimplyConnectedSpace.paths_homotopic ((P i).trans (liftedEdge i))
      (P (next i))).map q
    rw [Path.map_trans] at hd
    have h := edge_homotopic r hd
    rw [← edge_trans] at h
    exact (eq_inv_mul_iff_mul_eq.mpr h)
  simp_rw [he, next_eq_finRotate]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Equiv.prod_comp, inv_mul_cancel]

end WP.Topology.CanonicalOrientableBoundary

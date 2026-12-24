import Papers.WP.Proof.Geometry.ActualVertexCycleAngleTotals
import Papers.WP.Proof.Geometry.ActualDirichletPolygonArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.FinitePermutationQuotients

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual unoriented edge classes are the quotient by the original geometric
fixed-point-free side-pairing involution, with no separately supplied pairing data. -/
abbrev actualUnorientedEdgeClasses (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :=
  Quotient (involutionSetoid (actualEdgePairing Γ hf o F hD)
    (actualEdgePairing_involutive Γ hf o F hD))

def actualUnorientedEdgeClass (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : actualUnorientedEdgeClasses Γ hf o F hD :=
  Quotient.mk _ i

def actualUnorientedEdgeCount (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) : ℕ :=
  Nat.card (actualUnorientedEdgeClasses Γ hf o F hD)

theorem actualUnorientedEdgeClass_eq_iff (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i j : Fin (dirichletVertices Γ o F).card) :
    actualUnorientedEdgeClass Γ hf o F hD i = actualUnorientedEdgeClass Γ hf o F hD j ↔
      i = j ∨ actualEdgePairing Γ hf o F hD i = j := Quotient.eq

/-- Every actual unoriented edge has precisely its two original oriented boundary sides. -/
theorem actual_polygon_card_eq_twice_edge_count (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    (dirichletVertices Γ o F).card = 2 * actualUnorientedEdgeCount Γ hf o F hD := by
  have h := card_eq_two_mul_involution_quotient (actualEdgePairing Γ hf o F hD)
    (actualEdgePairing_involutive Γ hf o F hD) (actualEdgePairing_ne_self Γ hf o F hD)
  simpa only [Fintype.card_fin, actualUnorientedEdgeCount, actualUnorientedEdgeClasses] using h

/-- This is only an identity between genuine polygon counts and the genuine polygon
angle defect. It does not identify any Euler characteristic or define a genus. -/
theorem actual_polygon_defect_eq_count_defect (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    ((dirichletVertices Γ o F).card - 2 : ℝ) * Real.pi -
      ∑ i, actualDirichletVertexAngle Γ o F hD i =
        2 * Real.pi * ((actualUnorientedEdgeCount Γ hf o F hD : ℝ) -
          (actualFiniteVertexCycleCount Γ hf o F hD : ℝ) - 1) := by
  have hn : ((dirichletVertices Γ o F).card : ℝ) =
      2 * (actualUnorientedEdgeCount Γ hf o F hD : ℝ) := by
    exact_mod_cast actual_polygon_card_eq_twice_edge_count Γ hf o F hD
  rw [sum_actual_vertex_angles_eq_cycle_count Γ hf o F hD, hn]
  ring

theorem actual_polygon_count_defect_nonneg (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    0 ≤ 2 * Real.pi * ((actualUnorientedEdgeCount Γ hf o F hD : ℝ) -
      (actualFiniteVertexCycleCount Γ hf o F hD : ℝ) - 1) := by
  rw [← actual_polygon_defect_eq_count_defect Γ hf o F hD]
  exact actual_dirichlet_polygon_defect_nonneg Γ hf o F hD

/-- Original actual quotient area in terms of actual polygon quotient counts only. -/
theorem area_actual_polygon_counts (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    OrbitSurface.area Γ univ = ENNReal.ofReal
      (2 * Real.pi * ((actualUnorientedEdgeCount Γ hf o F hD : ℝ) -
        (actualFiniteVertexCycleCount Γ hf o F hD : ℝ) - 1)) := by
  rw [area_actual_dirichlet_polygon Γ hf o F hD,
    actual_polygon_defect_eq_count_defect Γ hf o F hD]

theorem volume_actual_polygon_counts (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    volume (dirichletCell Γ o) = ENNReal.ofReal
      (2 * Real.pi * ((actualUnorientedEdgeCount Γ hf o F hD : ℝ) -
        (actualFiniteVertexCycleCount Γ hf o F hD : ℝ) - 1)) := by
  rw [← area_univ_eq_volume_dirichletCell Γ o]
  exact area_actual_polygon_counts Γ hf o F hD

theorem toReal_area_actual_polygon_counts (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    (OrbitSurface.area Γ univ).toReal =
      2 * Real.pi * ((actualUnorientedEdgeCount Γ hf o F hD : ℝ) -
        (actualFiniteVertexCycleCount Γ hf o F hD : ℝ) - 1) := by
  rw [area_actual_polygon_counts Γ hf o F hD,
    ENNReal.toReal_ofReal (actual_polygon_count_defect_nonneg Γ hf o F hD)]

/-- Original normal group hypotheses construct the same actual core center/polygon and
its genuine finite-cycle/edge count area formula, with no Euler/CW input. -/
theorem exists_actual_polygon_count_area (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈
        WP.Geometry.HyperbolicCusps.deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        OrbitSurface.area Γ univ = ENNReal.ofReal
          (2 * Real.pi * ((actualUnorientedEdgeCount Γ hf o F hD : ℝ) -
            (actualFiniteVertexCycleCount Γ hf o F hD : ℝ) - 1)) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  exact ⟨o, ho, F, hD, area_actual_polygon_counts Γ hf o F hD⟩

end WP.Geometry.HyperbolicDirichlet

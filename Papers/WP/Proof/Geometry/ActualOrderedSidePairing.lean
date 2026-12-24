import Papers.WP.Proof.Geometry.ActualFacetComparisonSides

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicDirichlet

/-- The original inverse SL transformation reverses the actual cyclic facet endpoints.
The same next-index operation includes the closing edge; ideal endpoints are retained. -/
theorem actualEdgePairing_endpoints_reverse (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ)))
        (orderedDirichletVertex Γ o F hD i) =
      orderedDirichletVertex Γ o F hD
        (finRotate (dirichletVertices Γ o F).card (actualEdgePairing Γ hf o F hD i)) ∧
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ)))
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) =
      orderedDirichletVertex Γ o F hD (actualEdgePairing Γ hf o F hD i) := by
  let p := orderedDirichletVertex Γ o F hD
  let next := finRotate (dirichletVertices Γ o F).card
  let j := actualEdgePairing Γ hf o F hD i
  let γ := actualEdgeLabel Γ hf o F hD i
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))
  have hnorm (k : Fin (dirichletVertices Γ o F).card) : ‖p k‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD k).2
  have hnegative := (slKlein_orient_negative_iff ((γ⁻¹ : Γ) : SL(2, ℝ))
    (p i) (p (next i)) (klein (γ • o)) (hnorm i) (hnorm (next i))
    (klein_norm_lt_one (γ • o)).le).mpr (actual_edge_label_site_orientation_neg Γ hf o F hD i)
  have hcenter : kleinAction g (klein (γ • o)) = klein o := by
    rw [kleinAction_klein]
    change klein ((γ⁻¹ : Γ) • (γ • o)) = klein o
    rw [inv_smul_smul]
  change orient (kleinAction g (p i)) (kleinAction g (p (next i)))
    (kleinAction g (klein (γ • o))) < 0 at hnegative
  rw [hcenter] at hnegative
  obtain hsame | hreverse := actualEdgePartner_endpoints_unordered Γ hf o F hD i
  · change kleinAction g (p i) = p j ∧ kleinAction g (p (next i)) = p (next j) at hsame
    rw [hsame.1, hsame.2] at hnegative
    exact (not_lt_of_ge (actual_cyclic_edge_center_orientation Γ hf o F hD j).le hnegative).elim
  · exact hreverse

/-- Precise norm-one endpoint compatibility of the original endpoint-reversing pairing. -/
theorem actualEdgePairing_ideal_endpoints (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    (‖orderedDirichletVertex Γ o F hD i‖ = 1 →
      ‖orderedDirichletVertex Γ o F hD
        (finRotate (dirichletVertices Γ o F).card (actualEdgePairing Γ hf o F hD i))‖ = 1) ∧
    (‖orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)‖ = 1 →
      ‖orderedDirichletVertex Γ o F hD (actualEdgePairing Γ hf o F hD i)‖ = 1) := by
  have he := actualEdgePairing_endpoints_reverse Γ hf o F hD i
  constructor
  · intro hi
    rw [← he.1]
    exact norm_kleinAction_of_norm_one _ _ (kleinActionDenom_pos_closed _ _ hi.le).ne' hi
  · intro hi
    rw [← he.2]
    exact norm_kleinAction_of_norm_one _ _ (kleinActionDenom_pos_closed _ _ hi.le).ne' hi

/-- Actual endpoint-compatible side-pairing for the same constructed eighth-core center
and global Dirichlet polygon. No quotient presentation or vertex-cycle data are inputs. -/
theorem exists_actual_ordered_dirichlet_pairing (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ o : ℍ, OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8) ∧
      ∃ F : Finset Γ, ∃ hD : dirichletCell Γ o = finiteDirichletRegion Γ o F,
        Function.Involutive (actualEdgePairing Γ hf o F hD) ∧
        ∀ i : Fin (dirichletVertices Γ o F).card,
          actualEdgePairing Γ hf o F hD i ≠ i ∧
          actualEdgeLabel Γ hf o F hD (actualEdgePairing Γ hf o F hD i) =
            (actualEdgeLabel Γ hf o F hD i)⁻¹ ∧
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
            (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ)))
              (orderedDirichletVertex Γ o F hD i) =
            orderedDirichletVertex Γ o F hD
              (finRotate (dirichletVertices Γ o F).card (actualEdgePairing Γ hf o F hD i)) ∧
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
            (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ)))
              (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) =
            orderedDirichletVertex Γ o F hD (actualEdgePairing Γ hf o F hD i) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  refine ⟨o, ho, F, hD, actualEdgePairing_involutive Γ hf o F hD, ?_⟩
  intro i
  exact ⟨actualEdgePairing_ne_self Γ hf o F hD i, actualEdgePartner_label Γ hf o F hD i,
    actualEdgePairing_endpoints_reverse Γ hf o F hD i⟩

end WP.Geometry.HyperbolicDirichlet

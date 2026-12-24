import Papers.WP.Proof.Geometry.ActualPairedChordOrder

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Topology unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicDirichlet

/-- Weak order is reversed too, with equality retained at genuine actual endpoints. -/
theorem actualRetainedSidePairing_le_reverse (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z w : actualRetainedSide Γ o F hD δ i) :
    actualRetainedSideParameter Γ hf o F hD δ (actualEdgePairing Γ hf o F hD i)
        (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z) ≤
      actualRetainedSideParameter Γ hf o F hD δ (actualEdgePairing Γ hf o F hD i)
        (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i w) ↔
      actualRetainedSideParameter Γ hf o F hD δ i w ≤
        actualRetainedSideParameter Γ hf o F hD δ i z := by
  rw [← not_lt, ← not_lt, actualRetainedSidePairing_order_reverse]

/-- The true pairing sends a greatest original retained point EXACTLY to a least point
of the true partner. It quantifies actual points, not an assumed endpoint table. -/
theorem actualRetainedSidePairing_isMinOn_iff (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : actualRetainedSide Γ o F hD δ i) :
    IsMinOn (actualRetainedSideParameter Γ hf o F hD δ (actualEdgePairing Γ hf o F hD i))
      univ (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z) ↔
    IsMaxOn (actualRetainedSideParameter Γ hf o F hD δ i) univ z := by
  let E := actualRetainedSidePairingHomeomorph Γ hf o F hD δ i
  constructor
  · intro h w _
    exact (actualRetainedSidePairing_le_reverse Γ hf o F hD δ i z w).mp (h (mem_univ _))
  · intro h y _
    have hh := (actualRetainedSidePairing_le_reverse Γ hf o F hD δ i z (E.symm y)).mpr
      (h (mem_univ _))
    simpa only [mem_ofPred_eq,
      show actualRetainedSidePairingHomeomorph Γ hf o F hD δ i = E from rfl,
      E.apply_symm_apply] using hh

/-- The other endpoint direction is equally exact on the same actual retained subsets. -/
theorem actualRetainedSidePairing_isMaxOn_iff (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : actualRetainedSide Γ o F hD δ i) :
    IsMaxOn (actualRetainedSideParameter Γ hf o F hD δ (actualEdgePairing Γ hf o F hD i))
      univ (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z) ↔
    IsMinOn (actualRetainedSideParameter Γ hf o F hD δ i) univ z := by
  let E := actualRetainedSidePairingHomeomorph Γ hf o F hD δ i
  constructor
  · intro h w _
    exact (actualRetainedSidePairing_le_reverse Γ hf o F hD δ i w z).mp (h (mem_univ _))
  · intro h y _
    have hh := (actualRetainedSidePairing_le_reverse Γ hf o F hD δ i (E.symm y) z).mpr
      (h (mem_univ _))
    simpa only [mem_ofPred_eq,
      show actualRetainedSidePairingHomeomorph Γ hf o F hD δ i = E from rfl,
      E.apply_symm_apply] using hh

/-- Genuine endpoints exist on every nonempty compact retained side at positive δ.
The nonempty condition is necessary for arbitrary δ; small-depth nondegeneracy is a
separate actual geometric theorem, not silently supplied here. -/
theorem actualRetainedSide_exists_extrema (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ) (hδ : 0 < δ)
    (i : Fin (dirichletVertices Γ o F).card) (hne : (actualRetainedSide Γ o F hD δ i).Nonempty) :
    ∃ z w : actualRetainedSide Γ o F hD δ i,
      IsMinOn (actualRetainedSideParameter Γ hf o F hD δ i) univ z ∧
      IsMaxOn (actualRetainedSideParameter Γ hf o F hD δ i) univ w := by
  let : CompactSpace (actualRetainedSide Γ o F hD δ i) :=
    isCompact_iff_compactSpace.mp (isCompact_actualRetainedSide Γ hf o F hD δ hδ i)
  have hnu : (univ : Set (actualRetainedSide Γ o F hD δ i)).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨⟨z, hz⟩, mem_univ _⟩
  have hc : ContinuousOn (actualRetainedSideParameter Γ hf o F hD δ i) univ :=
    (continuous_actualRetainedSideParameter Γ hf o F hD δ i).continuousOn
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn hnu hc
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMaxOn hnu hc
  exact ⟨z, w, hz, hw⟩

/-- Least points of the actual retained side are unique, by the original chord coordinate. -/
theorem actualRetainedSide_min_unique (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z w : actualRetainedSide Γ o F hD δ i)
    (hz : IsMinOn (actualRetainedSideParameter Γ hf o F hD δ i) univ z)
    (hw : IsMinOn (actualRetainedSideParameter Γ hf o F hD δ i) univ w) : z=w := by
  apply actualRetainedSideParameter_injective Γ hf o F hD δ i
  exact le_antisymm (hz (mem_univ w)) (hw (mem_univ z))

/-- Greatest points are unique as well; these are actual original real points. -/
theorem actualRetainedSide_max_unique (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z w : actualRetainedSide Γ o F hD δ i)
    (hz : IsMaxOn (actualRetainedSideParameter Γ hf o F hD δ i) univ z)
    (hw : IsMaxOn (actualRetainedSideParameter Γ hf o F hD δ i) univ w) : z=w := by
  apply actualRetainedSideParameter_injective Γ hf o F hD δ i
  exact le_antisymm (hw (mem_univ z)) (hz (mem_univ w))

/-- Original normal-premise gluing result: every nonempty actual retained side has
unique genuine extremal endpoints, and the actual original deck homeomorphism reverses
them on its actual partner while preserving the original quotient point. -/
theorem actualRetainedSide_pair_extremal_endpoints (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (δ : ℝ) (hδ : 0 < δ) (i : Fin (dirichletVertices Γ o F).card)
    (hne : (actualRetainedSide Γ o F hD δ i).Nonempty) :
    ∃ z w : actualRetainedSide Γ o F hD δ i,
      IsMinOn (actualRetainedSideParameter Γ hf o F hD δ i) univ z ∧
      IsMaxOn (actualRetainedSideParameter Γ hf o F hD δ i) univ w ∧
      IsMaxOn (actualRetainedSideParameter Γ hf o F hD δ (actualEdgePairing Γ hf o F hD i))
        univ (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z) ∧
      IsMinOn (actualRetainedSideParameter Γ hf o F hD δ (actualEdgePairing Γ hf o F hD i))
        univ (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i w) ∧
      OrbitSurface.projection Γ (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z).val =
        OrbitSurface.projection Γ z.val ∧
      OrbitSurface.projection Γ (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i w).val =
        OrbitSurface.projection Γ w.val := by
  obtain ⟨z, w, hz, hw⟩ := actualRetainedSide_exists_extrema Γ hf o F hD δ hδ i hne
  exact ⟨z, w, hz, hw, (actualRetainedSidePairing_isMaxOn_iff Γ hf o F hD δ i z).mpr hz,
    (actualRetainedSidePairing_isMinOn_iff Γ hf o F hD δ i w).mpr hw,
    actualRetainedSidePairingHomeomorph_projection Γ hf o F hD δ i z,
    actualRetainedSidePairingHomeomorph_projection Γ hf o F hD δ i w⟩

end WP.Geometry.HyperbolicDirichlet

import Papers.WP.Proof.Geometry.ActualDepthCoreInvariance

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

namespace WP.Geometry.HyperbolicDirichlet

/-- A real point on an original full cyclic facet belongs to the original D, by its
actual finite comparison inequalities. Ideal endpoints need not be real points. -/
theorem mem_dirichletCell_of_cyclicSide (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : klein z ∈ actualCyclicEdge Γ o F hD i) : z ∈ dirichletCell Γ o := by
  rw [← actualEdgeLabel_contact Γ hf o F hD i] at hz
  rw [hD]
  intro a ha
  exact (dist_le_iff_klein_halfplane o (a • o) z).mpr (hz.1 a ha)

/-- Whole-facet pairing is realized on the actual upper half plane, with the ORIGINAL
inverse edge label. This is independent of any cusp period or cusp frame. -/
theorem cyclicSide_inverse_label_mem (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : klein z ∈ actualCyclicEdge Γ o F hD i) :
    klein ((actualEdgeLabel Γ hf o F hD i)⁻¹ • z) ∈
      actualCyclicEdge Γ o F hD (actualEdgePairing Γ hf o F hD i) := by
  rw [actualEdgePairing_apply, ← actualEdgePartner_whole_facet Γ hf o F hD i]
  refine ⟨klein z, hz, ?_⟩
  exact kleinAction_klein _ z

/-- The original inverse edge label respects the SAME intrinsic δ core test and maps
the entire retained piece to its true partner; D itself is not asserted Γ-invariant. -/
theorem retainedSide_inverse_label_mem (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : z ∈ actualRetainedSide Γ o F hD δ i) :
    (actualEdgeLabel Γ hf o F hD i)⁻¹ • z ∈
      actualRetainedSide Γ o F hD δ (actualEdgePairing Γ hf o F hD i) := by
  have hs := cyclicSide_inverse_label_mem Γ hf o F hD i z hz.1
  exact ⟨hs, truncatedCell_mem_of_deck Γ o δ _ z hz.2
    (mem_dirichletCell_of_cyclicSide Γ hf o F hD _ _ hs)⟩

/-- The same original positive edge label is the actual inverse map on the partner. -/
theorem retainedSide_label_mem (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ)
    (hz : z ∈ actualRetainedSide Γ o F hD δ (actualEdgePairing Γ hf o F hD i)) :
    actualEdgeLabel Γ hf o F hD i • z ∈ actualRetainedSide Γ o F hD δ i := by
  have hh := retainedSide_inverse_label_mem Γ hf o F hD δ
    (actualEdgePairing Γ hf o F hD i) z hz
  simp only [actualEdgePairing_apply] at hh
  rw [actualEdgePartner_label, inv_inv, actualEdgePartner_involutive] at hh
  exact hh

/-- Exact set membership under the true pairing, for every real depth δ. No finite
cut-segment/nonempty/height/endpoint assumption is introduced. -/
theorem retainedSide_inverse_label_iff (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : ℍ) :
    (actualEdgeLabel Γ hf o F hD i)⁻¹ • z ∈
      actualRetainedSide Γ o F hD δ (actualEdgePairing Γ hf o F hD i) ↔
        z ∈ actualRetainedSide Γ o F hD δ i := by
  constructor
  · intro hz
    have hh := retainedSide_label_mem Γ hf o F hD δ i _ hz
    simpa only [smul_inv_smul] using hh
  · exact retainedSide_inverse_label_mem Γ hf o F hD δ i z

/-- A genuine homeomorphism between the ORIGINAL retained sides with their original
subspace topologies. It restricts the original actual deck action, with the true inverse. -/
def actualRetainedSidePairingHomeomorph (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) :
    actualRetainedSide Γ o F hD δ i ≃ₜ
      actualRetainedSide Γ o F hD δ (actualEdgePairing Γ hf o F hD i) where
  toFun z := ⟨(actualEdgeLabel Γ hf o F hD i)⁻¹ • z.val,
    retainedSide_inverse_label_mem Γ hf o F hD δ i z.val z.property⟩
  invFun z := ⟨actualEdgeLabel Γ hf o F hD i • z.val,
    retainedSide_label_mem Γ hf o F hD δ i z.val z.property⟩
  left_inv z := Subtype.ext (smul_inv_smul _ z.val)
  right_inv z := Subtype.ext (inv_smul_smul _ z.val)
  continuous_toFun := ((continuous_const_smul _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const_smul _).comp continuous_subtype_val).subtype_mk _

/-- The homeomorphism is the actual ambient deck transformation pointwise. -/
theorem actualRetainedSidePairingHomeomorph_coe (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : actualRetainedSide Γ o F hD δ i) :
    (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z).val =
      (actualEdgeLabel Γ hf o F hD i)⁻¹ • z.val := rfl

/-- Its inverse retains the true ORIGINAL positive edge label. -/
theorem actualRetainedSidePairingHomeomorph_symm_coe (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card)
    (z : actualRetainedSide Γ o F hD δ (actualEdgePairing Γ hf o F hD i)) :
    ((actualRetainedSidePairingHomeomorph Γ hf o F hD δ i).symm z).val =
      actualEdgeLabel Γ hf o F hD i • z.val := rfl

/-- The true side gluing identifies exactly the same original quotient point. -/
theorem actualRetainedSidePairingHomeomorph_projection (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (δ : ℝ)
    (i : Fin (dirichletVertices Γ o F).card) (z : actualRetainedSide Γ o F hD δ i) :
    OrbitSurface.projection Γ (actualRetainedSidePairingHomeomorph Γ hf o F hD δ i z).val =
      OrbitSurface.projection Γ z.val := OrbitSurface.projection_smul Γ _ z.val

end WP.Geometry.HyperbolicDirichlet

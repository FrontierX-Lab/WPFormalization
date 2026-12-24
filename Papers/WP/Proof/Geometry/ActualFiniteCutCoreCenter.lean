import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPreservation
import Papers.WP.Proof.Geometry.GenericCuspDirichletHighFacets

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- The unchanged original component basepoint, in the original closed quotient. -/
def finiteCutOriginalPoint : Space (pieceGroup Δ F z) (pieceDomain Δ F z) :=
  ⟨OrbitSurface.projection (pieceGroup Δ F z) z,
    ⟨z, subset_closure (mem_cutComponent Δ F z hz), rfl⟩⟩

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem finiteCutOriginalPoint_mem_component :
    (finiteCutOriginalPoint Δ F z hz).val ∈ componentOrbitImage Δ F z :=
  ⟨z, mem_cutComponent Δ F z hz, rfl⟩

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

/-- The actual endpoint of the original z has a lift in U at the same intrinsic core depth. -/
theorem exists_finiteCutInteriorCoreCenter :
    ∃ o : ℍ, o ∈ cutComponent Δ F z ∧
      OrbitSurface.projection (pieceGroup Δ F z) o =
        (finiteCutCoreRetraction Δ F z hz hf (finiteCutOriginalPoint Δ F z hz)).val.val ∧
      OrbitSurface.projection (pieceGroup Δ F z) o ∈
        deepParabolicTruncation (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) := by
  have hcomp := finiteCutCoreRetraction_preserves_component Δ F z hz hf
    (finiteCutOriginalPoint Δ F z hz) (finiteCutOriginalPoint_mem_component Δ F z hz)
  obtain ⟨o, ho, heq⟩ := hcomp
  refine ⟨o, ho, heq, ?_⟩
  rw [heq]
  change ¬ (finiteCutCoreRetraction Δ F z hz hf (finiteCutOriginalPoint Δ F z hz)).val.val ∈
    parabolicThinPart (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz)
  intro hthin
  have hnot : (finiteCutCoreRetraction Δ F z hz hf (finiteCutOriginalPoint Δ F z hz)).val ∈
      (finiteCutCompactCore Δ F z hz)ᶜ := by
    rw [finiteCutCompactCore_complement]
    exact hthin
  exact hnot (finiteCutCoreRetraction Δ F z hz hf (finiteCutOriginalPoint Δ F z hz)).property

/-- Only the Dirichlet center is chosen anew: Γ_U, C_U, K, e and the defining z stay fixed. -/
def finiteCutInteriorCoreCenter : ℍ :=
  (exists_finiteCutInteriorCoreCenter Δ F z hz hf).choose

theorem finiteCutInteriorCoreCenter_mem_component :
    finiteCutInteriorCoreCenter Δ F z hz hf ∈ cutComponent Δ F z :=
  (exists_finiteCutInteriorCoreCenter Δ F z hz hf).choose_spec.1

theorem finiteCutInteriorCoreCenter_projection_endpoint :
    OrbitSurface.projection (pieceGroup Δ F z) (finiteCutInteriorCoreCenter Δ F z hz hf) =
      (finiteCutCoreRetraction Δ F z hz hf (finiteCutOriginalPoint Δ F z hz)).val.val :=
  (exists_finiteCutInteriorCoreCenter Δ F z hz hf).choose_spec.2.1

theorem finiteCutInteriorCoreCenter_in_core :
    OrbitSurface.projection (pieceGroup Δ F z) (finiteCutInteriorCoreCenter Δ F z hz hf) ∈
      deepParabolicTruncation (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) :=
  (exists_finiteCutInteriorCoreCenter Δ F z hz hf).choose_spec.2.2

/-- The actual representative, signed shift and frame supply every generic input internally. -/
theorem finiteCutInteriorCoreCenter_high_facets (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    ∃ Y : ℝ, |cuspClassShift (pieceGroup Δ F z) c| /
        (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) < Y ∧
      ∃ Fhigh : Finset (pieceGroup Δ F z), ∀ x : ℍ,
        Y < ((cuspClassFrame (pieceGroup Δ F z) c)⁻¹ • x).im →
        (x ∈ dirichletCell (pieceGroup Δ F z) (finiteCutInteriorCoreCenter Δ F z hz hf) ↔
          ∀ a ∈ Fhigh, dist x (finiteCutInteriorCoreCenter Δ F z hz hf) ≤
            dist x (a • finiteCutInteriorCoreCenter Δ F z hz hf)) :=
  exists_dirichlet_high_tail_facets_at_depth (pieceGroup Δ F z)
    (finiteCutInteriorCoreCenter Δ F z hz hf) (finiteCutCoreDepth Δ F z hz)
    (finiteCutCoreDepth_pos Δ F z hz) (finiteCutInteriorCoreCenter_in_core Δ F z hz hf)
    (cuspClassPrimitive (pieceGroup Δ F z) c).val
    (cuspClassPrimitive (pieceGroup Δ F z) c).property
    (cuspClassFrame (pieceGroup Δ F z) c) (cuspClassShift (pieceGroup Δ F z) c)
    (cuspClassShift_ne_zero (pieceGroup Δ F z) c) (cuspClassFrame_form (pieceGroup Δ F z) c)

/-- The same finite comparisons cut the same actual C_U above that same cusp threshold. -/
theorem finiteCutInteriorCoreCenter_clipped_high_facets
    (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    ∃ Y : ℝ, |cuspClassShift (pieceGroup Δ F z) c| /
        (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) < Y ∧
      ∃ Fhigh : Finset (pieceGroup Δ F z), ∀ x : ℍ,
        Y < ((cuspClassFrame (pieceGroup Δ F z) c)⁻¹ • x).im →
        (x ∈ fundamentalDomain (pieceGroup Δ F z) (pieceDomain Δ F z)
            (finiteCutInteriorCoreCenter Δ F z hz hf) ↔
          x ∈ pieceDomain Δ F z ∧
            ∀ a ∈ Fhigh, dist x (finiteCutInteriorCoreCenter Δ F z hz hf) ≤
              dist x (a • finiteCutInteriorCoreCenter Δ F z hz hf)) := by
  obtain ⟨Y, hY, Fhigh, hFhigh⟩ := finiteCutInteriorCoreCenter_high_facets Δ F z hz hf c
  refine ⟨Y, hY, Fhigh, ?_⟩
  intro x hx
  change (x ∈ dirichletCell _ _ ∧ x ∈ pieceDomain Δ F z) ↔ _
  rw [hFhigh x hx, and_comm]

variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- The original Q projection of the new center is exactly the original endpoint, not a new core. -/
theorem finiteCutInteriorCoreCenter_Q_project :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).project
        (finiteCutInteriorCoreCenter Δ F z hz hf) =
      (finiteCutCoreRetraction Δ F z hz hf (finiteCutOriginalPoint Δ F z hz)).val := by
  apply Subtype.ext
  rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _
    (subset_closure (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))]
  exact finiteCutInteriorCoreCenter_projection_endpoint Δ F z hz hf

end WP.Geometry.HyperbolicModel.FiniteCut

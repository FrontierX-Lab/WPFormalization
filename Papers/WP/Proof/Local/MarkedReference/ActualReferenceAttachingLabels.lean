import Papers.WP.Proof.Geometry.ActualClosedCuspCylinders
import Papers.WP.Proof.Geometry.ActualCompleteFiniteType

/-! The original reference cusp labels are exactly the attaching circles
of the original closed cusp cylinders. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.CompleteFiniteType WP.Topology

variable (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
variable (hf : OrbitSurface.area G univ ≠ ⊤)
variable (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4)

/-- Genuine cusp labels of the actual intrinsic boundary of the compact
reference truncation. -/
def actualReferenceAttachingLabels :
    ConnectedComponents (coreBoundary G δ) ≃ ParabolicCuspClass G :=
  (StandardOrientable.componentsEquiv (coreBoundaryHomeomorph G δ)).trans
    (actualCoreBoundaryComponentsEquiv G hf δ hδ hsmall)

/-- The original marked boundary component of a core point is its exact
closed cusp cylinder at the same reference depth. -/
theorem actualReferenceClosedEnd_attach_label
    (c : ParabolicCuspClass G) (p : deepParabolicTruncation G δ) :
    p.val ∈ (actualClosedCuspCylinders G δ hδ hsmall).ends c ↔
      ∃ hb : p ∈ coreBoundary G δ,
        actualReferenceAttachingLabels G hf δ hδ hsmall (ConnectedComponents.mk (⟨p,hb⟩ :
          coreBoundary G δ)) = c := by
  have hNot : ∀ d : ParabolicCuspClass G, p.val ∉ cuspClassRegionAt G δ d := by
    intro d hd
    have hp := p.property
    change p.val ∉ parabolicThinPart G δ at hp
    rw [parabolicThinPart_eq_cuspClassRegions] at hp
    exact hp (mem_iUnion.mpr ⟨d,hd⟩)
  have hLabel {hb : p ∈ coreBoundary G δ} (d : ParabolicCuspClass G)
      (hd : p.val ∈ frontier (cuspClassRegionAt G δ d)) :
      actualReferenceAttachingLabels G hf δ hδ hsmall
        (ConnectedComponents.mk (⟨p,hb⟩ : coreBoundary G δ)) = d := by
    exact actualCoreBoundaryComponentsEquiv_mk G hf δ hδ hsmall d ⟨p.val,hb⟩ hd
  constructor
  · intro hc
    have hFront : p.val ∈ frontier (cuspClassRegionAt G δ c) := by
      rw [frontier,(isOpen_cuspClassRegionAt G δ c).interior_eq]
      exact ⟨hc,hNot c⟩
    have hb : p ∈ coreBoundary G δ := by
      change p.val ∈ frontier (deepParabolicTruncation G δ)
      rw [actualCoreFrontier_eq_cuspClass_frontiers G hf δ hδ hsmall]
      exact mem_iUnion.mpr ⟨c,hFront⟩
    exact ⟨hb,hLabel c hFront⟩
  · rintro ⟨hb,hc⟩
    have hp : p.val ∈ frontier (deepParabolicTruncation G δ) := hb
    rw [actualCoreFrontier_eq_cuspClass_frontiers G hf δ hδ hsmall] at hp
    obtain ⟨d,hd⟩ := mem_iUnion.mp hp
    have hEq : d = c := (hLabel d hd).symm.trans hc
    exact frontier_subset_closure (hEq ▸ hd)

end WP.V5.Local.MarkedReference

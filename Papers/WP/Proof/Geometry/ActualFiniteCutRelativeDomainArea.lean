import Papers.WP.Proof.Geometry.ActualFiniteCutFiniteHalfplanes
import Papers.WP.Proof.Geometry.CompactConvexRestrictedArea

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

/-- The SAME true relative domain has the original restricted canonical area,
without any finite-area assertion on the whole intrinsic orbit surface. -/
theorem volume_relativeFiniteCutDomain_eq_canonical :
    volume (relativeFiniteCutDomain Δ F z hz hf) =
      canonicalArea (pieceGroup Δ F z) (pieceDomain Δ F z) univ :=
  (canonicalArea_eq_volume_fundamentalDomain (pieceGroup Δ F z) (pieceDomain Δ F z)
    (finiteCutInteriorCoreCenter Δ F z hz hf)
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)).symm

theorem volume_relativeFiniteCutDomain_le_ambient :
    volume (relativeFiniteCutDomain Δ F z hz hf) ≤ OrbitSurface.area Δ univ := by
  rw [volume_relativeFiniteCutDomain_eq_canonical]
  exact canonicalArea_le_ambient Δ F z hz

theorem volume_relativeFiniteCutDomain_pos_lt_top :
    0 < volume (relativeFiniteCutDomain Δ F z hz hf) ∧
      volume (relativeFiniteCutDomain Δ F z hz hf) < ⊤ := by
  refine ⟨volume_fundamentalDomain_pos (pieceGroup Δ F z) (pieceDomain Δ F z)
    (finiteCutInteriorCoreCenter Δ F z hz hf) ?_,
    lt_of_le_of_lt (volume_relativeFiniteCutDomain_le_ambient Δ F z hz hf)
      (lt_top_iff_ne_top.mpr hf)⟩
  exact component_subset_interior_domain Δ F z
    (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf)

variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- The volume bridge identifies the original actual AreaQ, not a fresh area definition. -/
theorem volume_relativeFiniteCutDomain_eq_actualQ :
    volume (relativeFiniteCutDomain Δ F z hz hf) =
      (finiteCutQuotientSurface Δ hf F hs hd z hz).area univ :=
  volume_relativeFiniteCutDomain_eq_canonical Δ F z hz hf

end WP.Geometry.HyperbolicModel.FiniteCut

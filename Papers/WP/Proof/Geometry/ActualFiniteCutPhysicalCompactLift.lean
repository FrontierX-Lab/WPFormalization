import Papers.WP.Proof.Geometry.ActualFiniteCutFinitePhysicalSupports

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- The whole physical part of the true domain is controlled by the original K lift at new o. -/
theorem relative_physical_klein_subset_core :
    klein '' (frontier C ∩ D) ⊆ klein '' relativeFiniteCutCoreLift Δ F z hz hf := by
  rintro w ⟨x, hx, rfl⟩
  exact ⟨x, relative_physical_frontier_in_core Δ F z hz hf x hx.2 hx.1, rfl⟩

variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

include hs hd in
/-- Compactness of the entire physical frontier in D, without compactness of Q or D. -/
theorem relative_physical_frontier_compact : IsCompact (frontier C ∩ D) := by
  apply (relativeFiniteCutCoreLift_compact Δ F z hz hf hs hd).of_isClosed_subset
  · exact isClosed_frontier.inter
      (fundamentalDomain_closed Γ C o (pieceDomain_closed Δ F z))
  · intro x hx
    exact relative_physical_frontier_in_core Δ F z hz hf x hx.2 hx.1

include hs hd in
/-- Its actual Klein image is compact in the open disk, not just in the closed ideal disk. -/
theorem relative_physical_klein_compact : IsCompact (klein '' (frontier C ∩ D)) :=
  (relative_physical_frontier_compact Δ F z hz hf hs hd).image continuous_klein

/-- The original AreaQ projection of every such point lies in precisely the original K. -/
theorem relative_physical_Q_project_mem_core (x : ℍ) (hxD : x ∈ D)
    (hxF : x ∈ frontier C) :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).project x ∈ finiteCutCompactCore Δ F z hz := by
  have hx := relative_physical_frontier_in_core Δ F z hz hf x hxD hxF
  change x ∈ dirichletCell Γ o ∧ OrbitSurface.projection Γ x ∈
    Subtype.val '' finiteCutCompactCore Δ F z hz at hx
  obtain ⟨p, hp, hpx⟩ := hx.2
  have he : (finiteCutQuotientSurface Δ hf F hs hd z hz).project x = p := by
    apply Subtype.ext
    rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x hxD.2]
    exact hpx.symm
  rwa [he]

end WP.Geometry.HyperbolicModel.FiniteCut

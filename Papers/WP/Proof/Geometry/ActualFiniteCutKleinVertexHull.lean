import Papers.WP.Proof.Geometry.ActualFiniteCutRelativeDomainArea
import Papers.WP.Proof.Geometry.FiniteAreaAffineKleinVertices

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- The actual real-domain area excludes exterior affine points and all ideal arcs.
The vertices are the TRUE extreme points of the original whole affine region, not
an arbitrary finite generating set; redundant constraints are not asserted to be edges. -/
theorem exists_actual_relative_finite_vertex_hull :
    ∃ G : Finset Γ, 1 ∉ G ∧
      ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
        (∀ a : G, ℓ (.inl a) = kleinComparisonAffine o (a.val • o)) ∧
        (∀ i : T, ∃ c ∈ F, ∃ δ : Δ, i.val = axisLift Δ c δ ∧
          ℓ (.inr i) = centerOrientedAffine (boundaryAxisAffine (liftFrame Δ c δ)) (klein z)) ∧
        (∀ i, ∀ x ∈ D, ℓ i (klein x) ≤ 0) ∧
        (∀ i, ℓ i (klein o) < 0) ∧
        klein '' D = ball (0 : ℂ) 1 ∩ affineRegion ℓ ∧
        closure (klein '' D) = affineRegion ℓ ∧
        affineRegion ℓ ⊆ closedBall (0 : ℂ) 1 ∧
        IsCompact (affineRegion ℓ) ∧
        convexHull ℝ (affineVertices ℓ : Set ℂ) = closure (klein '' D) ∧
        closure (klein '' D) ∩ sphere (0 : ℂ) 1 ⊆ (affineVertices ℓ : Set ℂ) ∧
        (closure (klein '' D) ∩ sphere (0 : ℂ) 1).Finite ∧
        ∀ x : ℍ, x ∈ D ↔ klein x ∈ convexHull ℝ (affineVertices ℓ : Set ℂ) := by
  classical
  obtain ⟨G, hG, ℓ, hseam, hphysical, hsupport, hstrict, _hfront, heq, hpoint⟩ :=
    exists_relative_finite_supporting_halfplanes Δ F z hz hf hs hd
  have himage : klein '' D = ball (0 : ℂ) 1 ∩ affineRegion ℓ := by
    rw [heq]
    ext w
    simp [affineRegion]
  obtain ⟨hsub, hcompact, hclosure, hhull, hideal, hfinite⟩ :=
    finite_area_affine_klein_region ℓ o D hstrict himage
      (volume_relativeFiniteCutDomain_pos_lt_top Δ F z hz hf).2.ne
  refine ⟨G, hG, ℓ, hseam, hphysical, hsupport, hstrict, himage, hclosure, hsub,
    hcompact, hhull.trans hclosure.symm, ?_, ?_, ?_⟩
  · simpa only [hclosure] using hideal
  · simpa only [hclosure] using hfinite
  · intro x
    rw [hhull]
    exact hpoint x

end WP.Geometry.HyperbolicModel.FiniteCut

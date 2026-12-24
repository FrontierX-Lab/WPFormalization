import Papers.WP.Proof.Geometry.CompactKleinDirichlet
import Papers.WP.Proof.Geometry.FiniteAffineHull
import Papers.WP.Proof.Geometry.AffineFrontierSegments
import Mathlib.Analysis.Convex.Strict.Extreme

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane Topology
open Set Metric MeasureTheory

namespace WP.Geometry.FiniteHalfspaces

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.PlanarFaces

variable {ι : Type*} [Finite ι]

/-- A finite strict affine family has a genuine open neighborhood of its actual center. -/
lemma center_interior_affineRegion_of_strict (f : ι → ℂ →ᴬ[ℝ] ℝ) (c : ℂ)
    (hc : ∀ i, f i c < 0) : c ∈ interior (affineRegion f) := by
  let U := ⋂ i, {w : ℂ | f i w < 0}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt (f i).continuous continuous_const
  have hsub : U ⊆ affineRegion f := by
    intro w hw i
    exact (mem_iInter.mp hw i).le
  exact interior_maximal hsub hU (mem_iInter.mpr hc)

/-- If a real finite-volume hyperbolic region is EXACTLY this finite affine disk-cut,
its WHOLE affine region is a compact genuine finite vertex hull. Every ideal point is
one of the actual extreme vertices; no ideal arc is supplied as an assumption. -/
theorem finite_area_affine_klein_region (f : ι → ℂ →ᴬ[ℝ] ℝ) (o : ℍ) (A : Set ℍ)
    (hstrict : ∀ i, f i (klein o) < 0)
    (himage : klein '' A = ball (0 : ℂ) 1 ∩ affineRegion f)
    (hvol : volume A ≠ ⊤) :
    affineRegion f ⊆ closedBall (0 : ℂ) 1 ∧
      IsCompact (affineRegion f) ∧
      closure (klein '' A) = affineRegion f ∧
      convexHull ℝ (affineVertices f : Set ℂ) = affineRegion f ∧
      affineRegion f ∩ sphere (0 : ℂ) 1 ⊆ (affineVertices f : Set ℂ) ∧
      (affineRegion f ∩ sphere (0 : ℂ) 1).Finite := by
  have hcenter := center_interior_affineRegion_of_strict f (klein o) hstrict
  have hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1 := by
    apply convex_finite_poincare_preimage_subset_closedBall _ (convex_affineRegion f)
      (klein o) hcenter (klein_norm_lt_one o) A hvol
    intro x hx
    have hxP : klein x ∈ affineRegion f := by simpa only [extendedKlein_coe] using hx
    have hxB : klein x ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one x
    obtain ⟨y, hy, he⟩ := himage.symm.subset ⟨hxB, hxP⟩
    exact klein_injective he ▸ hy
  have hcompact : IsCompact (affineRegion f) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_affineRegion f) hsub
  have hclosure : closure (klein '' A) = affineRegion f := by
    rw [himage]
    exact closure_convex_disk_cut _ (isClosed_affineRegion f) (convex_affineRegion f)
      hsub (klein o) (interior_subset hcenter)
      (by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one o)
  have hideal : affineRegion f ∩ sphere (0 : ℂ) 1 ⊆ (affineVertices f : Set ℂ) := by
    rw [coe_affineVertices]
    intro x hx
    apply inter_extremePoints_subset_extremePoints_of_subset (𝕜 := ℝ) hsub
    exact ⟨hx.1, (StrictConvexSpace.extremePoints_closedBall_eq_sphere
      (x := (0 : ℂ)) (r := (1 : ℝ))).symm.subset hx.2⟩
  exact ⟨hsub, hcompact, hclosure, convexHull_affineVertices f hcompact, hideal,
    (affineVertices f).finite_toSet.subset hideal⟩

end WP.Geometry.FiniteHalfspaces

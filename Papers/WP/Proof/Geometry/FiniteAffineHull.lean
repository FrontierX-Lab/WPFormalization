import Papers.WP.Proof.Geometry.FiniteAffineExtreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms

noncomputable section
open Set Metric Topology

namespace WP.Geometry.FiniteHalfspaces

variable {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical vertices: exactly the extreme points, not an arbitrary generating list. -/
def affineVertices (f : ι → E →ᴬ[ℝ] ℝ) : Finset E :=
  (finite_extremePoints_affineRegion f).toFinset

@[simp] theorem coe_affineVertices (f : ι → E →ᴬ[ℝ] ℝ) :
    (affineVertices f : Set E) = (affineRegion f).extremePoints ℝ := by
  simp [affineVertices]

omit [Finite ι] in
theorem convex_affineRegion (f : ι → E →ᴬ[ℝ] ℝ) : Convex ℝ (affineRegion f) := by
  have he : affineRegion f = ⋂ i, (f i) ⁻¹' Iic 0 := by ext x; simp [affineRegion]
  rw [he]
  exact convex_iInter fun i => Convex.affine_preimage (f i).toAffineMap (convex_Iic 0)

/-- Krein–Milman becomes an exact finite convex hull because the actual extreme set is
finite and its convex hull is closed.  Compactness is the ordinary mathematical premise. -/
theorem convexHull_affineVertices (f : ι → E →ᴬ[ℝ] ℝ)
    (hcompact : IsCompact (affineRegion f)) :
    convexHull ℝ (affineVertices f : Set E) = affineRegion f := by
  rw [coe_affineVertices]
  rw [← ((finite_extremePoints_affineRegion f).isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints hcompact (convex_affineRegion f)

end WP.Geometry.FiniteHalfspaces

import Papers.WP.Proof.Geometry.ActualFiniteCutComponents
import Papers.WP.Proof.Geometry.QuotientTubeDistance

/-! Literal finite-radius neighborhoods of the SAME actual closed cut core
inside its COMPLETE intrinsic subgroup quotient. The ambient metric is never
substituted for this quotient metric, and no collar/injectivity is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CutNeighborhood
open Set Metric WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ]

/-- Project the actual closed component upstairs to its actual complete
intrinsic quotient. This may be noncompact because cusp tails are retained. -/
def coreImage (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Set (OrbitSurface (FiniteCut.pieceGroup Δ F z)) :=
  OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) '' FiniteCut.pieceDomain Δ F z

/-- The original intrinsic radius, not an ambient restricted distance. -/
def coreNeighborhood (F : Finset (Classes.Primitive Δ)) (z : ℍ) (R : ℝ) :
    Set (OrbitSurface (FiniteCut.pieceGroup Δ F z)) :=
  {p | Metric.infDist p (coreImage Δ F z) < R}

theorem coreNeighborhood_open (F : Finset (Classes.Primitive Δ)) (z : ℍ) (R : ℝ) :
    IsOpen (coreNeighborhood Δ F z R) :=
  isOpen_lt (Metric.continuous_infDist_pt _) continuous_const

theorem coreImage_subset_neighborhood (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (R : ℝ) (hR : 0<R) : coreImage Δ F z ⊆ coreNeighborhood Δ F z R := by
  intro p hp
  change Metric.infDist p (coreImage Δ F z) < R
  rw [Metric.infDist_zero_of_mem hp]
  exact hR

theorem infDist_coreImage_projection (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z∈FiniteCut.cutOpen Δ F) (x : ℍ) :
    Metric.infDist (OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) x)
      (coreImage Δ F z) = Metric.infDist x (FiniteCut.pieceDomain Δ F z) := by
  apply OrbitSurface.infDist_projection_image_eq
    (FiniteCut.pieceGroup Δ F z) (FiniteCut.pieceDomain Δ F z)
    ⟨z,subset_closure (FiniteCut.mem_cutComponent Δ F z hz)⟩
  exact FiniteCut.pieceDomain_invariant Δ F z

@[simp] theorem projection_mem_neighborhood (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z∈FiniteCut.cutOpen Δ F) (R : ℝ) (x : ℍ) :
    OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) x ∈ coreNeighborhood Δ F z R ↔
      Metric.infDist x (FiniteCut.pieceDomain Δ F z)<R := by
  change Metric.infDist _ _ < R ↔ _
  rw [infDist_coreImage_projection Δ F z hz x]

theorem projection_preimage_neighborhood (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z∈FiniteCut.cutOpen Δ F) (R : ℝ) :
    OrbitSurface.projection (FiniteCut.pieceGroup Δ F z) ⁻¹' coreNeighborhood Δ F z R =
      {x | Metric.infDist x (FiniteCut.pieceDomain Δ F z)<R} := by
  ext x
  exact projection_mem_neighborhood Δ F z hz R x

end WP.V5.Stage1.CutNeighborhood

import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshRealization
/-! Equilateral triangulation under a normalized second-order normal chart estimate. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

open WP.V5.MeasuredGeometry

def inverseScale (δ : ℝ) : NNReal := (320000 / δ).toNNReal

def forwardScale (δ : ℝ) : NNReal := (320 * δ).toNNReal

theorem inverseScale_pos {δ : ℝ} (h : 0 < δ) : 0 < inverseScale δ :=
  Real.toNNReal_pos.mpr (by positivity)

theorem forwardScale_pos {δ : ℝ} (h : 0 < δ) : 0 < forwardScale δ :=
  Real.toNNReal_pos.mpr (by positivity)

open _root_.Classical in
theorem triangulation (X : ProperPointedMeasured) [CompactSpace X] {δ ε : ℝ}
    (F : Frame X δ ε) (he : ε ≤ margin) :
    Nonempty (ClosedSurfaceTriangulation X (inverseScale δ) (forwardScale δ) (12 * δ)) := by
  let : Nonempty X := ⟨X.root⟩
  obtain ⟨S, hS, ⟨N⟩⟩ := Net.exists_net F
  let := hS.fintype
  obtain ⟨w, hw, hs⟩ := N.choose_protected he
  let := Fintype.ofFinite (N.Face w)
  refine ⟨{
    Face := N.Face w
    Vertex := S
    faceFinite := inferInstance
    vertexFinite := inferInstance
    vertices := N.vertices w
    vertexDistinct := fun T => T.injective
    faceDistinct := ?_
    vertexCover := Net.vertex_cover hw hs
    edgeFaceCount := Net.incidence hw hs
    homeomorph := Net.realization hw hs
    inverseDist := ?_
    forwardDist := ?_
    diameterLe := fun T p q => T.point_diameter hw p q
  }⟩
  · intro A B h
    apply A.ext
    ext v
    rw [A.mem_iff, B.mem_iff]
    have he := Finset.ext_iff.mp h v
    simpa [Net.vertices, mem_range] using he
  · intro T p q
    have := F.scale
    rw [inverseScale, Real.coe_toNNReal _ (by positivity)]
    exact T.point_inverse hw p q
  · intro T p q
    have := F.scale
    rw [forwardScale, Real.coe_toNNReal _ (by positivity)]
    exact T.point_forward hw p q

end WP.V5.Spectral.PlanarCutoffs.Mesh

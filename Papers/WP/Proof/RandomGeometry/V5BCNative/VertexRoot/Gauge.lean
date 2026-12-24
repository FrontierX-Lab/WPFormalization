import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.Corners

/-! Actual common-lambda recentering changes neither triangle shears nor
geodesic gluing points. These are representation computations, proved here;
no published gluing or RN source field is used to assert them. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

def scaleTriple (s : ℝ) (L : LambdaTriple) : LambdaTriple := fun j => s * L j

theorem horocycleData_scale (s : ℝ) (L : LambdaTriple)
    (hs : s ≠ 0) :
    horocycleData (scaleTriple s L) =
      ((horocycleData L).1 / s, (horocycleData L).2.1 / s, s * (horocycleData L).2.2) := by
  dsimp [horocycleData, scaleTriple]
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  apply Prod.ext
  · field_simp
  · apply Prod.ext <;> field_simp

theorem sideCentre_scale (s : ℝ) (L : LambdaTriple)
    (hs : 0 < s) (hL : ∀ j, 0 < L j) (j : Fin 3) :
    sideCentre (scaleTriple s L) j = sideCentre L j := by
  have hd0 : 0 < (horocycleData L).1 := by
    dsimp [horocycleData]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hL 1))
      (mul_pos (hL 0) (hL 2))
  have hd1 : 0 < (horocycleData L).2.1 := by
    dsimp [horocycleData]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hL 2))
      (mul_pos (hL 0) (hL 1))
  have hd2 : 0 < (horocycleData L).2.2 := by
    dsimp [horocycleData]
    exact div_pos (mul_pos (hL 1) (hL 2))
      (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hL 0))
  unfold sideCentre
  rw [horocycleData_scale s L hs.ne']
  simp only [Real.log_div hd0.ne' hs.ne', Real.log_div hd1.ne' hs.ne',
    Real.log_mul hs.ne' hd2.ne']
  split_ifs <;> ring

/-- Common scalar dictated by the actual selected following edge's label. -/
def rerootScale (c : Code) (m : VertexCorner c) : ℝ :=
  Real.exp (-followingLabel c m / 2)

theorem rerootScale_pos (c : Code) (m : VertexCorner c) : 0 < rerootScale c m :=
  Real.exp_pos _

def rerootedVertexLambdas (c : Code) (m : VertexCorner c) (v : Vertex c) : LambdaTriple :=
  scaleTriple (rerootScale c m) (vertexLambdas c v)

def rerootedVertexCentre (c : Code) (m : VertexCorner c) (v : Vertex c) (j : Fin 3) : ℝ :=
  match vertexAngles c v with
  | none => 0
  | some _ => sideCentre (rerootedVertexLambdas c m v) j

theorem rerootedVertexCentre_eq (c : Code) (m : VertexCorner c)
    (hL : ∀ (v : Vertex c) (j : Fin 3), 0 < vertexLambdas c v j)
    (v : Vertex c) (j : Fin 3) :
    rerootedVertexCentre c m v j = vertexCentre c v j := by
  cases he : vertexAngles c v with
  | none => simp [rerootedVertexCentre, vertexCentre, he]
  | some ab =>
    simp only [rerootedVertexCentre, vertexCentre, he]
    exact sideCentre_scale _ _ (rerootScale_pos c m) (hL v) j

theorem followingEdgePoint_recentered (c : Code) (R : RegularGluing c)
    (m : VertexCorner c)
    (hL : ∀ (v : Vertex c) (j : Fin 3), 0 < vertexLambdas c v j) :
    pieceMap c R.metric m.1 (triangleSide (followingPort c m.1 m.2)
      (rerootedVertexCentre c m m.1 (followingPort c m.1 m.2))) =
      followingEdgePoint c R m := by
  rw [rerootedVertexCentre_eq c m hL]
  rfl

/-- The pointwise tree-edge gluing formula is invariant under this common
lambda gauge. This is the actual side pairing, not just a numerical bound. -/
theorem tree_pairing_recentered (c : Code) (m : VertexCorner c)
    (hL : ∀ (v : Vertex c) (j : Fin 3), 0 < vertexLambdas c v j)
    (v w : Vertex c) (j k : Fin 3) (t : ℝ) :
    triangleSide k (rerootedVertexCentre c m v j + rerootedVertexCentre c m w k - t) =
      triangleSide k (vertexCentre c v j + vertexCentre c w k - t) := by
  rw [rerootedVertexCentre_eq c m hL, rerootedVertexCentre_eq c m hL]

end WP.V5.Brownian.BC.VertexRoot

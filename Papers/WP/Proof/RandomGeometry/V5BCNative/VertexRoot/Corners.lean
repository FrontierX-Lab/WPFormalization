import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.WPMarkedPrefix

/-! Actual vertex/corner marks on the fixed BC incidence carrier. A cubic
root has three corners; a leaf has one. This is not a uniform-tip mark or a
one-spine tree with an artificial incoming root inserted at a cubic vertex. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common Common.Followup

def degree (c : Code) (v : Vertex c) : ℕ :=
  match vertexAngles c v with | none => 1 | some _ => 3

theorem degree_pos (c : Code) (v : Vertex c) : 0 < degree c v := by
  unfold degree
  cases vertexAngles c v <;> norm_num

theorem degree_le_three (c : Code) (v : Vertex c) : degree c v ≤ 3 := by
  unfold degree
  cases vertexAngles c v <;> norm_num

abbrev Corner (c : Code) (v : Vertex c) := Fin (degree c v)
abbrev VertexCorner (c : Code) := Σ v : Vertex c, Corner c v

/-- A corner is indexed by its following incident side in BC's clockwise
convention. A leaf's unique following tree side is side 0. -/
def followingPort (c : Code) (v : Vertex c) (j : Corner c v) : Fin 3 :=
  ⟨j.val, lt_of_lt_of_le j.isLt (degree_le_three c v)⟩

theorem followingPort_leaf (c : Code) (v : Vertex c) (j : Corner c v)
    (hv : IsLeaf c v) : followingPort c v j = 0 := by
  apply Fin.ext
  have h := j.isLt
  change vertexAngles c v = none at hv
  simp only [degree, hv] at h
  simp only [followingPort, Fin.val_zero]
  omega

def uniformCorner (c : Code) (v : Vertex c) : Measure (Corner c v) :=
  (degree c v : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformCorner_probability (c : Code) (v : Vertex c) :
    IsProbabilityMeasure (uniformCorner c v) := by
  constructor
  rw [uniformCorner, Measure.smul_apply]
  rw [Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.ne_of_gt (degree_pos c v)))
    (ENNReal.natCast_ne_top _)

/-- Retain the same full decorated graph and distinguish its actual vertex
and cyclic corner. No re-decoding into the old leaf-rooted tree is performed. -/
def attachUniformCorner (c : Code) (v : Vertex c) : Measure (VertexCorner c) :=
  (uniformCorner c v).map (Sigma.mk v)

theorem measurable_attachUniformCorner (c : Code) [Countable (Vertex c)] :
    Measurable (attachUniformCorner c) := measurable_of_countable _

def vertexCornerLaw (c : Code) : Measure (VertexCorner c) :=
  (vertexUniform c).bind (attachUniformCorner c)

theorem measurable_forgetCorner (c : Code) :
    Measurable (Sigma.fst : VertexCorner c → Vertex c) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro v
  exact measurable_const

/-- Forgetting an actually uniform corner recovers the original vertex law.
There is no degree bias at the red binary-tree vertex level. -/
theorem vertexCornerLaw_forget (c : Code) [Countable (Vertex c)] :
    (vertexCornerLaw c).map Sigma.fst = vertexUniform c := by
  ext A hA
  rw [Measure.map_apply (measurable_forgetCorner c) hA, vertexCornerLaw,
    Measure.bind_apply ((measurable_forgetCorner c) hA)
      (measurable_attachUniformCorner c).aemeasurable]
  have he : (fun v : Vertex c => attachUniformCorner c v (Sigma.fst ⁻¹' A)) =
      A.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext v
    letI := uniformCorner_probability c v
    have hi : Measurable (Sigma.mk v : Corner c v → VertexCorner c) :=
      WP.V5.BC.measurable_sigma_inclusion v
    rw [attachUniformCorner, Measure.map_apply hi ((measurable_forgetCorner c) hA)]
    change (uniformCorner c v) {i : Corner c v | v ∈ A} = A.indicator (fun _ => 1) v
    by_cases hv : v ∈ A <;> simp [hv]
  rw [he]
  change (∫⁻ v, A.indicator (1 : Vertex c → ℝ≥0∞) v ∂vertexUniform c) = _
  exact lintegral_indicator_one hA

/-- The following edge's RELATIVE label, before recentering. The old root
gauge is kept only as coordinates on the same complete graph. -/
def followingLabel (c : Code) (m : VertexCorner c) : ℝ :=
  incomingLabel c m.1 + match vertexAngles c m.1 with
  | none => 0
  | some ab => if followingPort c m.1 m.2 = 0 then 0
    else if followingPort c m.1 m.2 = 1 then leftLabelIncrement ab.1 ab.2
    else rightLabelIncrement ab.1 ab.2

def recenteredLabel (c : Code) (m : VertexCorner c) (oldLabel : ℝ) : ℝ :=
  oldLabel - followingLabel c m

theorem recentered_following_edge_zero (c : Code) (m : VertexCorner c) :
    recenteredLabel c m (followingLabel c m) = 0 := sub_self _

def followingEdgePoint (c : Code) (R : RegularGluing c) (m : VertexCorner c) :
    GluedSurface c R.metric :=
  pieceMap c R.metric m.1 (triangleSide (followingPort c m.1 m.2)
    (vertexCentre c m.1 (followingPort c m.1 m.2)))

/-- Actual area-rooted metric-measure space after a vertex/corner mark and
its triangle-area mark. It retains the exact same carrier, ambient metric
and unrenormalized full area. Corners do not alter the sampled area point. -/
def areaRootedSpace (c : Code) (R : RegularGluing c) (m : VertexCorner c) (z : Triangle) :
    WP.V5.MeasuredGeometry.ProperPointedMeasured :=
  { R.pointedMeasured with root := pieceMap c R.metric m.1 z }

theorem areaRootedSpace_measure (c : Code) (R : RegularGluing c)
    (m : VertexCorner c) (z : Triangle) :
    (areaRootedSpace c R m z).measure = gluedArea c R.metric := rfl

theorem areaRootedSpace_corner_independent (c : Code) (R : RegularGluing c)
    (v : Vertex c) (i j : Corner c v) (z : Triangle) :
    areaRootedSpace c R ⟨v,i⟩ z = areaRootedSpace c R ⟨v,j⟩ z := rfl

end WP.V5.Brownian.BC.VertexRoot

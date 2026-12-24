import Papers.WP.Proof.RandomGeometry.V5BCNative.RawBlobDomain.RawAdmissible
import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.All

/-! Ordinary Euclidean opposite-angle cuts in BC's raw corner variables.
The side order and graph are the actual fixed finite tree, not a free decoder. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def rawOppositeAngle (ab : ℝ × ℝ) (j : Fin 3) : ℝ :=
  if j=0 then ab.1+ab.2-Real.pi else if j=1 then Real.pi-ab.2 else Real.pi-ab.1

def RawNonobtuse (s : Shape) (y : Coordinates s) (v : VertexIndex s) (j : Fin 3) : Prop :=
  match (vertexPartitionEquiv s).symm v with
  | Sum.inl i => rawOppositeAngle (cubicAngles s y i) j ≤ Real.pi/2
  | Sum.inr _ => True

def RawCutPair (s : Shape) (y : Coordinates s) (v : VertexIndex s) (j : Fin 3)
    (w : VertexIndex s) (k : Fin 3) : Prop :=
  indexedPaired s v j w k ∧ RawNonobtuse s y v j ∧ RawNonobtuse s y w k

def RawCutRules (p : PatchShape) (y : Coordinates p.shape) : Prop :=
  ∀ (v w : VertexIndex p.shape) (j k : Fin 3), indexedPaired p.shape v j w k →
    (IsInterior p v ∧ IsInterior p w → ¬RawCutPair p.shape y v j w k) ∧
    (IsInterior p v ∧ ¬IsInterior p w → RawCutPair p.shape y v j w k) ∧
    (¬IsInterior p v ∧ IsInterior p w → RawCutPair p.shape y v j w k)

theorem rawOppositeAngle_nonobtuse_iff (ab : ℝ × ℝ) (hab : ab ∈ positiveAngleTriangle) (j : Fin 3) :
    rawOppositeAngle (rawAnglePair ab) j ≤ Real.pi/2 ↔ headNonobtuse ab j := by
  fin_cases j
  · change rawOppositeAngle (rawAnglePair ab) 0 ≤ Real.pi/2 ↔ headNonobtuse ab 0
    rw [headNonobtuse_incoming_iff ab hab]
    dsimp [rawOppositeAngle,rawAnglePair]
    constructor <;> intro h <;> linarith
  · change rawOppositeAngle (rawAnglePair ab) 1 ≤ Real.pi/2 ↔ headNonobtuse ab 1
    rw [headNonobtuse_left_iff ab hab]
    simp [rawOppositeAngle,rawAnglePair]
  · change rawOppositeAngle (rawAnglePair ab) 2 ≤ Real.pi/2 ↔ headNonobtuse ab 2
    rw [headNonobtuse_right_iff ab hab]
    simp [rawOppositeAngle,rawAnglePair]

theorem rawNonobtuse_iff_actual (s : Shape) (θ : ℝ) (x : Coordinates s)
    (hx : StrictAdmissible θ s x) (v : VertexIndex s) (j : Fin 3) :
    RawNonobtuse s (rawCoordinates s x) v j ↔
      NonobtuseHalf (.inl ⟨s,x⟩) (vertexIndexEquiv ⟨s,x⟩ v) j := by
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv s).surjective v
  cases z with
  | inl i =>
    simp only [RawNonobtuse,Equiv.symm_apply_apply]
    rw [raw_cubicAngles]
    exact (rawOppositeAngle_nonobtuse_iff _ (strict_cubicAngles_positive s θ x hx i) j).trans
      (actual_NonobtuseHalf_head _ _ _ (actual_vertexAngles_cubic ⟨s,x⟩ i) j).symm
  | inr i =>
    simp only [RawNonobtuse,Equiv.symm_apply_apply]
    rw [NonobtuseHalf,actual_vertexAngles_leaf]

theorem rawCutPair_iff_actual (s : Shape) (θ : ℝ) (x : Coordinates s)
    (hx : StrictAdmissible θ s x) (v w : VertexIndex s) (j k : Fin 3) :
    RawCutPair s (rawCoordinates s x) v j w k ↔
      CutPair (.inl ⟨s,x⟩) (vertexIndexEquiv ⟨s,x⟩ v) j (vertexIndexEquiv ⟨s,x⟩ w) k := by
  unfold RawCutPair CutPair
  rw [rawNonobtuse_iff_actual s θ x hx v j,rawNonobtuse_iff_actual s θ x hx w k,
    actual_Paired_indexed]

theorem rawCutRules_iff_actual (p : PatchShape) (θ : ℝ) (x : Coordinates p.shape)
    (hx : StrictAdmissible θ p.shape x) :
    RawCutRules p (rawCoordinates p.shape x) ↔ PatchCutRules p x := by
  unfold RawCutRules PatchCutRules
  simp only [rawCutPair_iff_actual p.shape θ x hx]
  constructor
  · intro h v w j k hp
    exact h v w j k ((actual_Paired_indexed ⟨p.shape,x⟩ v j w k).mp hp)
  · intro h v w j k hp
    exact h v w j k ((actual_Paired_indexed ⟨p.shape,x⟩ v j w k).mpr hp)

end WP.V5.Brownian.BC.CyclicReroot

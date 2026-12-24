import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicStrict.All

/-! Measurability of the actual finite geometric nonobtuse, paired and cut
predicates on the SAME full angle arrays. No validity premise or decoder is
used to define the measurability target. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem measurable_cubicAngles (s : Shape) : ∀ i : CubicIndex s,
    Measurable (fun x : Coordinates s => cubicAngles s x i) := by
  induction s with
  | nil => intro i; exact Empty.elim i
  | node u l r hl hr =>
    cases u
    intro i
    rcases i with _ | (i | i)
    · exact WP.V5.BC.measurable_firstAngles l r
    · exact (hl i).comp (WP.V5.BC.measurable_leftCoordinates l r)
    · exact (hr i).comp (WP.V5.BC.measurable_rightCoordinates l r)

theorem measurable_headQuadratic (j : Fin 3) :
    Measurable (fun ab : ℝ × ℝ => sideQuadratic (headLambdas ab) j) := by
  fin_cases j <;> dsimp [sideQuadratic,headLambdas] <;> fun_prop

theorem measurableSet_headNonobtuse (j : Fin 3) : MeasurableSet {ab | headNonobtuse ab j} :=
  measurableSet_le measurable_const (measurable_headQuadratic j)

theorem measurableSet_indexed_Nonobtuse (s : Shape) (v : VertexIndex s) (j : Fin 3) :
    MeasurableSet {x : Coordinates s | NonobtuseHalf (.inl ⟨s,x⟩) (vertexIndexEquiv ⟨s,x⟩ v) j} := by
  obtain ⟨z,rfl⟩ := (vertexPartitionEquiv s).surjective v
  cases z with
  | inl i =>
    have he : {x : Coordinates s | NonobtuseHalf (.inl ⟨s,x⟩)
        (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inl i))) j} =
        {x | headNonobtuse (cubicAngles s x i) j} := by
      ext x
      exact actual_NonobtuseHalf_head (.inl ⟨s,x⟩) _ _ (actual_vertexAngles_cubic ⟨s,x⟩ i) j
    rw [he]
    exact (measurableSet_headNonobtuse j).preimage (measurable_cubicAngles s i)
  | inr i =>
    have he : {x : Coordinates s | NonobtuseHalf (.inl ⟨s,x⟩)
        (vertexIndexEquiv ⟨s,x⟩ (vertexPartitionEquiv s (Sum.inr i))) j} = univ := by
      ext x
      simp only [mem_setOf_eq,mem_univ,iff_true]
      rw [NonobtuseHalf,actual_vertexAngles_leaf ⟨s,x⟩ i]
      trivial
    rw [he]
    exact MeasurableSet.univ

theorem measurableSet_indexed_Paired (s : Shape) (v w : VertexIndex s) (j k : Fin 3) :
    MeasurableSet {x : Coordinates s | Paired (.inl ⟨s,x⟩)
      (vertexIndexEquiv ⟨s,x⟩ v) j (vertexIndexEquiv ⟨s,x⟩ w) k} := by
  have he : {x : Coordinates s | Paired (.inl ⟨s,x⟩)
      (vertexIndexEquiv ⟨s,x⟩ v) j (vertexIndexEquiv ⟨s,x⟩ w) k} =
      {x : Coordinates s | indexedPaired s v j w k} := by
    ext x
    exact actual_Paired_indexed ⟨s,x⟩ v j w k
  rw [he]
  exact (measurable_const : Measurable (fun _ : Coordinates s => indexedPaired s v j w k)).setOf

theorem measurableSet_indexed_CutPair (s : Shape) (v w : VertexIndex s) (j k : Fin 3) :
    MeasurableSet {x : Coordinates s | CutPair (.inl ⟨s,x⟩)
      (vertexIndexEquiv ⟨s,x⟩ v) j (vertexIndexEquiv ⟨s,x⟩ w) k} := by
  exact (measurableSet_indexed_Paired s v w j k).inter
    ((measurableSet_indexed_Nonobtuse s v j).inter (measurableSet_indexed_Nonobtuse s w k))

end WP.V5.Brownian.BC.CyclicReroot

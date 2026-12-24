import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginCubicCenter
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestFinalGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDelaunayAngles

/-! The original ordinary cubic Delaunay condition survives the actual
finite forest coding, including each attachment and the rotations it uses. -/
noncomputable section
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot RootForestEdges RootForestGeometry FiniteForestCoding FiniteAnySidePriorProposal
open PairedSideHeight FiniteForestGeometry CyclicReroot WP.V5.Brownian.BC.Geometry

private theorem graftAngles_eq_forest (d : FiniteForestSeed)
    (v : GraftVertex (finiteGraftedData d)) :
    graftAngles (finiteGraftedData d) v = forestVertexAngles d v := by cases v <;> rfl

private theorem oppositeAngle_forest_rotation (d : FiniteForestSeed)
    (v : Vertex (.inl (fullForestTree d))) (ab : ℝ × ℝ) (j : Fin 3) :
    cubicSeamOppositeAngle ((if fullForestRotated d v then rotateAngles else id) ab) j =
      cubicSeamOppositeAngle ab (turnSide (fullForestRotation d v) j) := by
  cases h : fullForestRotated d v
  · simp [h,fullForestRotation,turnSide]
  · have ht (i : Fin 3) : turnSide 2 i = i+1 := by fin_cases i <;> decide
    simp only [h,fullForestRotation,ite_true,ht]
    fin_cases j <;> norm_num [cubicSeamOppositeAngle,rotateAngles,Fin.add_def] <;> ring

/-- The original strict Delaunay inequality at every paired cubic side
of the actual finite graft, in the same physical side indexing. -/
theorem finiteGraft_cubic_angle_sum_lt (d : FiniteForestSeed) (hb : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    {v w : GraftVertex (finiteGraftedData d)} {j k : Fin 3}
    (h : graftPaired (finiteGraftedData d) v j w k)
    (ab ef : ℝ × ℝ) (hV : graftAngles (finiteGraftedData d) v = some ab)
    (hW : graftAngles (finiteGraftedData d) w = some ef) :
    cubicSeamOppositeAngle ab j + cubicSeamOppositeAngle ef k < Real.pi := by
  let t : StrictFiniteTree 0 := ⟨fullForestTree d,fullForestTree_strict d hb hc⟩
  let U := fullForestVertexEquiv d
  let v' := U.symm v
  let w' := U.symm w
  let j' := (portRotation (fullForestRotation d v')).symm j
  let k' := (portRotation (fullForestRotation d w')).symm k
  have hv : U v' = v := U.apply_symm_apply _
  have hw : U w' = w := U.apply_symm_apply _
  have hj : turnSide (fullForestRotation d v') j' = j := by
    rw [←portRotation_apply]
    exact (portRotation (fullForestRotation d v')).apply_symm_apply _
  have hk : turnSide (fullForestRotation d w') k' = k := by
    rw [←portRotation_apply]
    exact (portRotation (fullForestRotation d w')).apply_symm_apply _
  have hPair : Paired (.inl t.val) v' j' w' k' := by
    apply (fullForestPairing d hb v' w' j' k').mpr
    rw [show fullForestVertexEquiv d v' = v from hv,
      show fullForestVertexEquiv d w' = w from hw,hj,hk]
    exact h
  let a := (if fullForestRotated d v' then rotateAngles else id) ab
  let e := (if fullForestRotated d w' then rotateAngles else id) ef
  have hA : vertexAngles (.inl t.val) v' = some a := by
    rw [fullForestAngles,show fullForestVertexEquiv d v' = v from hv,←graftAngles_eq_forest,hV]
    rfl
  have hE : vertexAngles (.inl t.val) w' = some e := by
    rw [fullForestAngles,show fullForestVertexEquiv d w' = w from hw,←graftAngles_eq_forest,hW]
    rfl
  have hStrict : cubicSeamOppositeAngle a j' + cubicSeamOppositeAngle e k' < Real.pi := by
    rcases hPair with hPair | hPair
    · exact actual_adjacent_cubic_opposite_angles_sum_lt_pi t v' w' a e hA hE j' k' hPair
    · rw [add_comm]
      exact actual_adjacent_cubic_opposite_angles_sum_lt_pi t w' v' e a hE hA k' j' hPair
  dsimp only [a,e] at hStrict
  rw [oppositeAngle_forest_rotation,oppositeAngle_forest_rotation,hj,hk] at hStrict
  exact hStrict

end WP.V5.Brownian.BC.GraftDeterministic

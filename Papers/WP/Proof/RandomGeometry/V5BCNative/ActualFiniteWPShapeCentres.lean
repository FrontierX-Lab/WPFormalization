import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCFiniteForestLogLambdaMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.PositiveAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Original fixed-shape side centres are linear readouts of the literal
two cubic log-lambda ratios, independent of decorations along the path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry SideDevelopment

/-- Physical side centres in the original triple orientation. -/
def actualFiniteRelativeCentre (p : ℝ × ℝ) (j : Fin 3) : ℝ :=
  if j = 0 then p.1 - p.2 else if j = 1 then p.2 else -p.1

private theorem actual_finite_side_centre_relative (L : LambdaTriple) (h : ∀ j, 0 < L j)
    (j : Fin 3) : sideCentre L j = actualFiniteRelativeCentre
      (Real.log (L 1) - Real.log (L 0),Real.log (L 2) - Real.log (L 0)) j := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h0 : Real.log (horocycleData L).1 =
      Real.log (Real.sqrt 2) + Real.log (L 1) - (Real.log (L 0) + Real.log (L 2)) := by
    change Real.log (Real.sqrt 2 * L 1 / (L 0 * L 2)) = _
    rw [Real.log_div (mul_pos h2 (h 1)).ne' (mul_pos (h 0) (h 2)).ne',
      Real.log_mul h2.ne' (h 1).ne',Real.log_mul (h 0).ne' (h 2).ne']
  have h1 : Real.log (horocycleData L).2.1 =
      Real.log (Real.sqrt 2) + Real.log (L 2) - (Real.log (L 0) + Real.log (L 1)) := by
    change Real.log (Real.sqrt 2 * L 2 / (L 0 * L 1)) = _
    rw [Real.log_div (mul_pos h2 (h 2)).ne' (mul_pos (h 0) (h 1)).ne',
      Real.log_mul h2.ne' (h 2).ne',Real.log_mul (h 0).ne' (h 1).ne']
  have h2' : Real.log (horocycleData L).2.2 =
      Real.log (L 1) + Real.log (L 2) - (Real.log (Real.sqrt 2) + Real.log (L 0)) := by
    change Real.log (L 1 * L 2 / (Real.sqrt 2 * L 0)) = _
    rw [Real.log_div (mul_pos (h 1) (h 2)).ne' (mul_pos h2 (h 0)).ne',
      Real.log_mul (h 1).ne' (h 2).ne',Real.log_mul h2.ne' (h 0).ne']
  dsimp only [sideCentre,actualFiniteRelativeCentre]
  rw [h0,h1,h2']
  split_ifs <;> ring

private theorem fixed_cubic_uses_coordinate (s : Shape) (i : CubicIndex s) :
    ∃ j : Fin s.numNodes, ∀ x : Coordinates s, cubicAngles s x i = x j := by
  induction s with
  | nil => exact Empty.elim i
  | node u l r hl hr =>
    cases u
    rcases i with _ | (i | i)
    · exact ⟨⟨0,by simp only [BinaryTree.numNodes]; omega⟩,fun _ => rfl⟩
    · obtain ⟨j,hj⟩ := hl i
      exact ⟨⟨j.val + 1,by have := j.isLt; simp only [BinaryTree.numNodes]; omega⟩,fun x =>
        hj (leftCoordinates l r x)⟩
    · obtain ⟨j,hj⟩ := hr i
      exact ⟨⟨l.numNodes + j.val + 1,by have := j.isLt; simp only [BinaryTree.numNodes]; omega⟩,
        fun x => hj (rightCoordinates l r x)⟩

/-- The physical centre at a fixed address is a single ambient relative
coordinate formula. Invalid addresses and folded vertices contribute zero. -/
def actualFiniteShapeRelativeCentre (s : Shape) (z : Coordinates s) (p : List Bool) (j : Fin 3) :
    ℝ := by
  classical
  exact if h : HasAddress s p then
    match (vertexPartitionEquiv s).symm
      (.inr (Classical.choose (nodeAddress_surjective s p h))) with
    | .inl i => actualFiniteRelativeCentre (cubicAngles s z i) j
    | .inr _ => 0
  else 0

theorem continuous_actual_finite_shape_relative_centre
    (s : Shape) (p : List Bool) (j : Fin 3) :
    Continuous (fun z => actualFiniteShapeRelativeCentre s z p j) := by
  classical
  by_cases h : HasAddress s p
  · simp only [actualFiniteShapeRelativeCentre,dite_eq_left h]
    cases he : (vertexPartitionEquiv s).symm
        (.inr (Classical.choose (nodeAddress_surjective s p h))) with
    | inl i =>
      obtain ⟨k,hk⟩ := fixed_cubic_uses_coordinate s i
      simp_rw [hk]
      unfold actualFiniteRelativeCentre
      split_ifs
      · exact (continuous_apply k).fst.sub (continuous_apply k).snd
      · exact (continuous_apply k).snd
      · exact (continuous_apply k).fst.neg
    | inr _ => exact continuous_const
  · simp only [actualFiniteShapeRelativeCentre,dite_eq_right h]
    exact continuous_const

/-- In the full relative coordinate space the literal centre is a
smooth linear expression on the fixed finite shape. -/
theorem contDiff_actual_finite_shape_relative_centre (s : Shape) (p : List Bool) (j : Fin 3) :
    ContDiff ℝ 1 (fun z => actualFiniteShapeRelativeCentre s z p j) := by
  classical
  by_cases h : HasAddress s p
  · simp only [actualFiniteShapeRelativeCentre,dite_eq_left h]
    cases he : (vertexPartitionEquiv s).symm
        (.inr (Classical.choose (nodeAddress_surjective s p h))) with
    | inl i =>
      obtain ⟨k,hk⟩ := fixed_cubic_uses_coordinate s i
      simp_rw [hk]
      have hP := (ContinuousLinearMap.proj (R := ℝ) k :
        Coordinates s →L[ℝ] ℝ × ℝ).contDiff (n := 1)
      unfold actualFiniteRelativeCentre
      split_ifs
      · exact hP.fst.sub hP.snd
      · exact hP.snd
      · exact hP.fst.neg
    | inr _ => exact contDiff_const
  · simp only [actualFiniteShapeRelativeCentre,dite_eq_right h]
    exact contDiff_const

/-- The fixed relative formula reads the true centre on every original
strict finite realization, in exactly the same address and side. -/
theorem actual_finite_shape_relative_centre_readout (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (p : List Bool) (j : Fin 3) :
    actualFiniteShapeRelativeCentre s (bcFiniteForestLogLambdaRatios s x) p j =
      addressCentre (.inl ⟨s, x⟩) p j := by
  classical
  let t : FiniteTree := ⟨s, x⟩
  by_cases h : HasAddress s p
  · have hp := (finite_validAddress_iff t p).mpr h
    let k := Classical.choose (nodeAddress_surjective s p h)
    have hk : nodeAddress s k = p := Classical.choose_spec (nodeAddress_surjective s p h)
    let v := addressVertex (.inl t) p hp
    have hV : vertexIndexEquiv t (.inr k) = v := by
      apply Subtype.ext
      change some (nodeAddress s k) = some p
      rw [hk]
    change actualFiniteShapeRelativeCentre s _ p j = addressCentre (.inl t) p j
    rw [addressCentre_eq (.inl t) p hp,actualFiniteShapeRelativeCentre,dite_eq_left h]
    change (match (vertexPartitionEquiv s).symm (.inr k) with
      | .inl i => actualFiniteRelativeCentre
          (cubicAngles s (bcFiniteForestLogLambdaRatios s x) i) j
      | .inr _ => 0) = vertexCentre (.inl t) v j
    cases hi : (vertexPartitionEquiv s).symm (.inr k) with
    | inl i =>
      have hI := congrArg (vertexPartitionEquiv s) hi
      rw [Equiv.apply_symm_apply] at hI
      have hv : vertexIndexEquiv t (vertexPartitionEquiv s (.inl i)) = v := hI ▸ hV
      have ha := actual_vertexAngles_cubic t i
      rw [hv] at ha
      have hPos := strict_cubicAngles_positive s 0 x hx i
      obtain ⟨m,hm⟩ := fixed_cubic_uses_coordinate s i
      have hR : cubicAngles s (bcFiniteForestLogLambdaRatios s x) i =
          bcAngleLogLambdaRatios (cubicAngles s x i) := by
        rw [hm,hm]
        rfl
      have hL := vertexLambdas_positive (.inl t) hx v
      change actualFiniteRelativeCentre (cubicAngles s (bcFiniteForestLogLambdaRatios s x) i) j =
        vertexCentre (.inl t) v j
      rw [hR,actual_bc_vertex_log_lambda_ratios (.inl t) v _ ha hPos,vertexCentre,ha]
      exact (actual_finite_side_centre_relative _ hL j).symm
    | inr i =>
      have hI := congrArg (vertexPartitionEquiv s) hi
      rw [Equiv.apply_symm_apply] at hI
      have hv : vertexIndexEquiv t (vertexPartitionEquiv s (.inr i)) = v := hI ▸ hV
      have ha := actual_vertexAngles_leaf t i
      rw [hv] at ha
      simp only [vertexCentre,ha]
  · have hp : ¬ValidAddress (.inl t) p := fun a => h ((finite_validAddress_iff t p).mp a)
    simp only [actualFiniteShapeRelativeCentre,dite_eq_right h]
    change 0 = addressCentre (.inl t) p j
    rw [addressCentre,dite_eq_right hp]

end WP.V5.Brownian.BC.FiniteForestGeometry

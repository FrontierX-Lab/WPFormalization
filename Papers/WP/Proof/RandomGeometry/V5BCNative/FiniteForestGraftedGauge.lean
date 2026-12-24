import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGraftedStrict
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicLambda.EdgeLambda
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideBaseProposal.Target

/-! Common lambda scale on a connected tree of the original triangles.
The local ratios agree across every actual sewn edge. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot FiniteAnySidePriorProposal CyclicReroot SideDevelopment
open WP.V5.Brownian.BC.Geometry

private theorem firstChild_lambda_zero (d : FiniteForestSeed) (p : BlackPort d.1) :
    vertexLambdas (.inl (d.2.2 p)) (firstChildVertex (finiteGraftedData d) p).val 0 = 1 := by
  rw [vertexLambdas_zero]
  change Real.exp (0 / 2) = 1
  rw [zero_div,Real.exp_zero]

/-- Both actual sides of every forest edge read the same scaled lambda. -/
theorem forestPaired_lambda_eq (d : FiniteForestSeed) (hc : BlobPatchCell d.1 d.2.1.1)
    (hChild : ∀ p : BlackPort d.1, StrictAdmissible (Real.pi / 2) (d.2.2 p).1 (d.2.2 p).2)
    (v w : GraftVertex (finiteGraftedData d)) (j k : Fin 3) (h : forestPaired d v j w k) :
    forestLambda d v j = forestLambda d w k := by
  let g := finiteGraftedData d
  have hp : ValidCode (patchCode g) := strict_free _ _ _ hc.1
  have hq (p : BlackPort d.1) : ValidCode (.inl (d.2.2 p)) := strict_free _ _ _ (hChild p)
  have hCross (p : BlackPort d.1) (i : InteriorIndex d.1) (j : Fin 3)
      (h : Paired (patchCode g) (patchVertex g i) j (blackStub g p) 0) :
      forestLambda d (.inl i) j = forestLambda d (.inr ⟨p,firstChildVertex g p⟩) 0 := by
    change vertexLambdas (patchCode g) (patchVertex g i) j =
      incomingLambda (patchCode g) (blackStub g p) *
        vertexLambdas (.inl (d.2.2 p)) (firstChildVertex g p).val 0
    dsimp only [g]
    rw [firstChild_lambda_zero,mul_one,← vertexLambdas_zero]
    exact actual_Paired_lambda _ hp _ _ _ _ h
  rcases h with ⟨i,l,rfl,rfl,h⟩ | ⟨p,a,b,rfl,rfl,h⟩ |
    ⟨p,i,rfl,rfl,rfl,h⟩ | ⟨p,i,rfl,rfl,rfl,h⟩
  · exact actual_Paired_lambda _ hp _ _ _ _ h
  · exact congrArg (fun L => incomingLambda (patchCode g) (blackStub g p) * L)
      (actual_Paired_lambda _ (hq p) _ _ _ _ h)
  · exact hCross p i j h
  · exact (hCross p i k h).symm

/-- Equality at the two incidence ends propagates any local multiplier
to a single positive gauge on the code's actual finite-address tree. -/
theorem exists_common_lambda_gauge (c : Code) (hc : ValidCode c)
    (L : Vertex c → Fin 3 → ℝ)
    (hLocal : ∀ v, ∃ a : ℝ, 0 < a ∧ ∀ j, L v j = a * vertexLambdas c v j)
    (hEdge : ∀ v w j k, Paired c v j w k → L v j = L w k) :
    ∃ a : ℝ, 0 < a ∧ ∀ v j, L v j = a * vertexLambdas c v j := by
  choose a hPos ha using hLocal
  have hSame (v w : Vertex c) (j k : Fin 3) (h : Paired c v j w k) : a v = a w := by
    have hL := hEdge v w j k h
    rw [ha v j,ha w k,actual_Paired_lambda c hc v j w k h] at hL
    exact (mul_right_cancel₀ (vertexLambdas_positive c hc w k).ne') hL
  let A := a (rootVertex c)
  have hRead (p : List Bool) (hp : ValidAddress c p) : a (addressVertex c p hp) = A := by
    induction p using List.reverseRecOn with
    | nil =>
      have he : AdjacentSides c (rootVertex c) 0 (addressVertex c [] hp) 0 :=
        ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
      exact (hSame _ _ _ _ (Or.inl he)).symm
    | append_singleton p b ih =>
      have hParent := validAddress_of_snoc hp
      have he : AdjacentSides c (addressVertex c p hParent) (childSide b)
          (addressVertex c (p ++ [b]) hp) 0 :=
        ⟨rfl,p ++ [b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩
      exact (hSame _ _ _ _ (Or.inl he)).symm.trans (ih hParent)
  refine ⟨A,hPos _,fun v j => ?_⟩
  rw [ha]
  obtain ⟨p,hp⟩ := v
  cases p with
  | none => rfl
  | some p =>
    change a (addressVertex c p hp) * _ = A * _
    rw [hRead p hp]

/-- Equal actual angle type gives proportional lambda at every port.
Angle-free leaf triangles are covered by the same expression. -/
theorem lambda_ratio_of_equal_angles {c e : Code} (v : Vertex c) (w : Vertex e)
    (hAngles : vertexAngles c v = vertexAngles e w) :
    ∃ a : ℝ, 0 < a ∧ ∀ j, vertexLambdas c v j = a * vertexLambdas e w j := by
  let A := incomingLambda c v
  let B := incomingLambda e w
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  refine ⟨A/B,div_pos hA hB,fun j => ?_⟩
  cases h : vertexAngles e w with
  | none =>
    have hv := hAngles.trans h
    simp only [vertexLambdas,hv,h]
    change A = A/B * B
    field_simp
  | some ab =>
    rw [actual_vertexLambdas_head _ _ _ (hAngles.trans h),actual_vertexLambdas_head _ _ _ h]
    change A * headLambdas ab j = A/B * (B * headLambdas ab j)
    field_simp

/-- The actual one-step rotation of a cubic angle triple gives the
corresponding proportional rotated lambda triple. -/
theorem lambda_ratio_of_rotated_angles {c e : Code} (hc : ValidCode c)
    (v : Vertex c) (w : Vertex e) (ab : ℝ × ℝ) (hAb : ab ∈ positiveAngleTriangle)
    (hv : vertexAngles c v = some ab) (hw : vertexAngles e w = some (rotateAngles ab)) :
    ∃ a : ℝ, 0 < a ∧ ∀ j,
      vertexLambdas c v j = a * vertexLambdas e w ((finRotate 3).symm j) := by
  let A := incomingLambda c v
  let B := incomingLambda e w
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hQ : 0 < headLambdas ab 1 := by
    have h := vertexLambdas_positive c hc v 1
    rw [actual_vertexLambdas_head _ _ _ hv] at h
    exact pos_of_mul_pos_right h hA.le
  refine ⟨A * headLambdas ab 1 / B,div_pos (mul_pos hA hQ) hB,fun j => ?_⟩
  rw [actual_vertexLambdas_head _ _ _ hv,actual_vertexLambdas_head _ _ _ hw,
    rotateAngles_lambda_cycle _ hAb]
  have hj : ((finRotate 3).symm j) + 1 = j := by
    simpa only [finRotate_apply] using (finRotate 3).apply_symm_apply j
  rw [hj]
  change A * headLambdas ab j = A * headLambdas ab 1 / B *
    (B * (headLambdas ab j / headLambdas ab 1))
  field_simp

end WP.V5.Brownian.BC.FiniteForestCoding

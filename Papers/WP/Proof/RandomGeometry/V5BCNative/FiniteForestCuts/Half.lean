import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestOriginLevels.Levels

/-! The actual lambda-quadratic cut halves are unchanged by the EXISTING
finite-forest cyclic port diagram and ONE positive common lambda gauge. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteForestCuts
open Common VertexRoot FiniteAnySidePriorProposal FiniteForestGeometry FiniteUniformRootMark
open WP.V5.Brownian.BC.Geometry CyclicReroot

def sideQuadratic (L : Fin 3 → ℝ) (j : Fin 3) : ℝ := L (j+1)^2+L (j+2)^2-L j^2

def forestHalf (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d)) (j : Fin 3) : Prop :=
  forestLeaf d v ∨ 0 ≤ sideQuadratic (forestLambda d v) j

lemma original_half_iff (c : Code) (v : Vertex c) (j : Fin 3) :
    NonobtuseHalf c v j ↔ IsLeaf c v ∨ 0 ≤ sideQuadratic (vertexLambdas c v) j := by
  cases h : vertexAngles c v <;> simp [NonobtuseHalf,IsLeaf,h,sideQuadratic]

lemma sideQuadratic_positive_scale (A B : Fin 3 → ℝ) (r : Fin 3) (s : ℝ) (hs : 0<s)
    (hL : ∀ k,B (turnSide r k)=s*A k) (j : Fin 3) :
    (0 ≤ sideQuadratic A j) ↔ 0 ≤ sideQuadratic B (turnSide r j) := by
  unfold sideQuadratic
  rw [←turnSide_add r j 1,←turnSide_add r j 2,hL (j+1),hL (j+2),hL j]
  have he : (s*A (j+1))^2+(s*A (j+2))^2-(s*A j)^2=
      s^2*(A (j+1)^2+A (j+2)^2-A j^2) := by ring
  rw [he]
  exact (mul_nonneg_iff_of_pos_left (sq_pos_of_pos hs)).symm

lemma diagram_half (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (s : ℝ) (hs : 0<s)
    (hLeaf : ∀ v,IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v))
    (hL : ∀ v j,forestLambda d (e v) (turnSide (r v) j)=s*vertexLambdas (.inl (forgetMark q)) v j)
    (v : Vertex (.inl (forgetMark q))) (j : Fin 3) :
    NonobtuseHalf (.inl (forgetMark q)) v j ↔ forestHalf d (e v) (turnSide (r v) j) := by
  rw [original_half_iff,forestHalf,hLeaf]
  exact or_congr Iff.rfl (sideQuadratic_positive_scale _ _ (r v) s hs (hL v) j)

lemma root_half (d : FiniteForestSeed) (i : InteriorIndex d.1) (j : Fin 3) :
    forestHalf d (Sum.inl i) j ↔
      NonobtuseHalf (patchCode (finiteGraftedData d)) (patchVertex (finiteGraftedData d) i) j := by
  rw [original_half_iff]
  rfl

lemma child_half (d : FiniteForestSeed) (p : BlackPort d.1)
    (v : RealChildVertex (.inl (d.2.2 p))) (j : Fin 3) :
    forestHalf d (Sum.inr ⟨p,v⟩) j ↔ NonobtuseHalf (.inl (d.2.2 p)) v.val j := by
  rw [original_half_iff]
  change (IsLeaf (.inl (d.2.2 p)) v.val ∨ 0 ≤ sideQuadratic
    (fun k => incomingLambda (patchCode (finiteGraftedData d)) (blackStub (finiteGraftedData d) p)*
      vertexLambdas (.inl (d.2.2 p)) v.val k) j) ↔ _
  exact or_congr Iff.rfl (sideQuadratic_positive_scale _ _ 0 _ (Real.exp_pos _) (fun _ => rfl) j).symm

end WP.V5.Brownian.BC.FiniteForestCuts

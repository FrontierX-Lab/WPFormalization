import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginCactusProposal.Horocycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.PositiveAngles

/-! Positivity of the SAME physical origin scale, derived from the actual
strict angle cell. No scale or normalization property is a new premise. -/
noncomputable section
namespace WP.V5.Brownian.BC.OriginLevelDictionary
open Common VertexRoot
open WP.V5.Brownian.BC.Geometry

lemma actual_vertexOriginLength_positive (c : Code) (hc : ValidCode c) (v : Vertex c) :
    0 < vertexOriginLength c v := by
  have h0 := vertexLambdas_positive c hc v 0
  have h1 := vertexLambdas_positive c hc v 1
  have h2 := vertexLambdas_positive c hc v 2
  cases he : vertexAngles c v with
  | none =>
    simp only [vertexOriginLength,he,foldedLeafOriginLength]
    exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (Real.exp_pos _)
  | some ab =>
    simp only [vertexOriginLength,he,cubicOriginLength]
    positivity

lemma actual_finiteOriginScale_positive (t : StrictFiniteTree 0)
    [Fintype (Vertex (.inl t.val))] : 0 < finiteOriginScale t.val := by
  unfold finiteOriginScale
  exact Finset.sum_pos (fun v _ => actual_vertexOriginLength_positive (.inl t.val) t.property v)
    ⟨rootVertex (.inl t.val),Finset.mem_univ _⟩

end WP.V5.Brownian.BC.OriginLevelDictionary

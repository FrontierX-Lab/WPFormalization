import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.PositiveAngles

/-! Full literal gluing computations for rerooting at an actual vertex/corner.
The same graph is retained in an anchored address chart; its distinguished
vertex need not be a leaf. The relative lambda/label gauge is recentered. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.VertexRoot
open WP.V5.Brownian.BC.Geometry Common

theorem following_lambda (c : Code) (hc : ValidCode c) (m : VertexCorner c) :
    vertexLambdas c m.1 (followingPort c m.1 m.2) = Real.exp (followingLabel c m / 2) := by
  cases he : vertexAngles c m.1 with
  | none => simp [vertexLambdas, followingLabel, incomingLambda, he]
  | some ab =>
    obtain ⟨ha, hb, hab⟩ := vertexAngles_positive c hc m.1 ab he
    have hs : 0 < Real.sin (ab.1 + ab.2) :=
      Real.sin_pos_of_mem_Ioo ⟨add_pos ha hb, hab⟩
    have hsa : 0 < Real.sin ab.1 := Real.sin_pos_of_mem_Ioo ⟨ha, by linarith⟩
    have hsb : 0 < Real.sin ab.2 := Real.sin_pos_of_mem_Ioo ⟨hb, by linarith⟩
    by_cases h0 : followingPort c m.1 m.2 = 0
    · simp [vertexLambdas, followingLabel, he, h0, incomingLambda]
    · by_cases h1 : followingPort c m.1 m.2 = 1
      · simp only [vertexLambdas, followingLabel, he, h0, h1, ↓reduceIte,
          incomingLambda, leftLabelIncrement]
        norm_num only [Fin.reduceEq, ↓reduceIte]
        rw [show (incomingLabel c m.1 +
          2 * Real.log (Real.sin ab.1 / Real.sin (ab.1 + ab.2))) / 2 =
          incomingLabel c m.1 / 2 + Real.log (Real.sin ab.1 / Real.sin (ab.1 + ab.2)) by ring,
          Real.exp_add, Real.exp_log (div_pos hsa hs)]
        ring
      · simp only [vertexLambdas, followingLabel, he, h0, h1, ↓reduceIte,
          incomingLambda, rightLabelIncrement]
        rw [show (incomingLabel c m.1 +
          2 * Real.log (Real.sin ab.2 / Real.sin (ab.1 + ab.2))) / 2 =
          incomingLabel c m.1 / 2 + Real.log (Real.sin ab.2 / Real.sin (ab.1 + ab.2)) by ring,
          Real.exp_add, Real.exp_log (div_pos hsb hs)]
        ring

theorem rerooted_following_lambda_one (c : Code) (hc : ValidCode c) (m : VertexCorner c) :
    rerootedVertexLambdas c m m.1 (followingPort c m.1 m.2) = 1 := by
  rw [rerootedVertexLambdas, scaleTriple, following_lambda c hc m, rerootScale,
    ← Real.exp_add]
  convert Real.exp_zero using 1 <;> ring

def rerootedGluePair (c : Code) (m : VertexCorner c) (x y : RawPoint c) : Prop :=
  (∃ (v w : Vertex c) (j k : Fin 3) (t : ℝ), AdjacentSides c v j w k ∧
    x = (v, triangleSide j t) ∧
    y = (w, triangleSide k (rerootedVertexCentre c m v j +
      rerootedVertexCentre c m w k - t))) ∨
  (∃ (v : Vertex c) (t : ℝ), IsLeaf c v ∧
    x = (v, triangleSide 1 t) ∧ y = (v, triangleSide 2 (-t)))

theorem rerootedGluePair_eq (c : Code) (hc : ValidCode c) (m : VertexCorner c) :
    rerootedGluePair c m = GluePair c := by
  have hg : rerootedVertexCentre c m = vertexCentre c := by
    funext v j
    exact rerootedVertexCentre_eq c m (vertexLambdas_positive c hc) v j
  unfold rerootedGluePair GluePair
  rw [hg]

open Classical in
def rerootedLinkCost (c : Code) (m : VertexCorner c) (x y : RawPoint c) : ℝ≥0∞ :=
  if rerootedGluePair c m x y ∨ rerootedGluePair c m y x then 0
  else if x.1 = y.1 then edist x.2.val y.2.val else ∞

theorem rerootedLinkCost_eq (c : Code) (hc : ValidCode c) (m : VertexCorner c) :
    rerootedLinkCost c m = linkCost c := by
  unfold rerootedLinkCost linkCost
  rw [rerootedGluePair_eq c hc m]

open Classical in
def rerootedChainEDistance (c : Code) (m : VertexCorner c) (x y : RawPoint c) : ℝ≥0∞ :=
  ⨅ n : ℕ, ⨅ p : Fin (n+1) → RawPoint c,
    if p 0 = x ∧ p ⟨n, by omega⟩ = y then
      ∑ i : Fin n, rerootedLinkCost c m (p i.castSucc) (p i.succ) else ∞

theorem rerootedChainEDistance_eq (c : Code) (hc : ValidCode c) (m : VertexCorner c) :
    rerootedChainEDistance c m = chainEDistance c := by
  unfold rerootedChainEDistance chainEDistance
  rw [rerootedLinkCost_eq c hc m]

theorem cubicOriginLength_scale (s : ℝ) (L : LambdaTriple) (hs : s ≠ 0) :
    cubicOriginLength (scaleTriple s L) = cubicOriginLength L / s := by
  unfold cubicOriginLength scaleTriple
  field_simp

theorem foldedLeafOriginLength_scale (s L : ℝ) (hs : s ≠ 0) :
    foldedLeafOriginLength (s * L) = foldedLeafOriginLength L / s := by
  unfold foldedLeafOriginLength
  field_simp

def rerootedOriginLength (c : Code) (m : VertexCorner c) (v : Vertex c) : ℝ :=
  match vertexAngles c v with
  | none => foldedLeafOriginLength (rerootScale c m * incomingLambda c v)
  | some _ => cubicOriginLength (rerootedVertexLambdas c m v)

theorem rerootedOriginLength_eq (c : Code) (m : VertexCorner c) (v : Vertex c) :
    rerootedOriginLength c m v = vertexOriginLength c v / rerootScale c m := by
  cases he : vertexAngles c v with
  | none =>
    simp only [rerootedOriginLength, vertexOriginLength, he]
    exact foldedLeafOriginLength_scale _ _ (rerootScale_pos c m).ne'
  | some ab =>
    simp only [rerootedOriginLength, vertexOriginLength, he]
    exact cubicOriginLength_scale _ _ (rerootScale_pos c m).ne'

def rerootedFiniteOriginScale (t : FiniteTree) [Fintype (Vertex (.inl t))]
    (m : VertexCorner (.inl t)) : ℝ :=
  ∑ v : Vertex (.inl t), rerootedOriginLength (.inl t) m v

theorem rerootedFiniteOriginScale_eq (t : FiniteTree) [Fintype (Vertex (.inl t))]
    (m : VertexCorner (.inl t)) :
    rerootedFiniteOriginScale t m = finiteOriginScale t / rerootScale (.inl t) m := by
  simp only [rerootedFiniteOriginScale, rerootedOriginLength_eq, finiteOriginScale,
    Finset.sum_div]

/-- Unit-origin physical lambdas are unchanged. Only their relative gauge
was changed: no second physical root-length normalization is imposed. -/
theorem physical_lambda_rerooting (t : FiniteTree) [Fintype (Vertex (.inl t))]
    (m : VertexCorner (.inl t)) (v : Vertex (.inl t)) (j : Fin 3) :
    rerootedFiniteOriginScale t m * rerootedVertexLambdas (.inl t) m v j =
      finiteOriginScale t * vertexLambdas (.inl t) v j := by
  rw [rerootedFiniteOriginScale_eq]
  unfold rerootedVertexLambdas scaleTriple
  have hs := (rerootScale_pos (.inl t) m).ne'
  field_simp

end WP.V5.Brownian.BC.VertexRoot

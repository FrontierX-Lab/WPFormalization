import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinLocal
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginCubicCenter
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDelaunaySeamOrder

/-! Ordinary sewn sides have their actual common decorated corners.
Their affine plane comparison is controlled by one opposite corner. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot DecorationPath CanonicalGraftAtlas
open RootForestEdges RootForestGeometry SideDevelopment
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

theorem graftChart_pair_transition (g : GraftedData) {v w : GraftVertex g} {j k : Fin 3}
    (h : graftPaired g v j w k) :
    let D := canonicalGraftAtlas g
    let r := graftCentre g v j + graftCentre g w k
    D.chart w = D.chart v * (sideFrame j * (reversal r * (sideFrame k)⁻¹)) := by
  intro D r
  have he : D.chart v = D.chart w * seamMap j k r := by
    apply psl_eq_of_agree_two _ _ (sidePoint j 0) (sidePoint j 1)
      (fun h => zero_ne_one (sidePoint_injective j h))
    · rw [mul_smul,seamMap_smul]
      exact D.edge_match v w j k 0 h
    · rw [mul_smul,seamMap_smul]
      exact D.edge_match v w j k 1 h
  have hStep : D.chart w = D.chart v * developingStep j k r := by
    rw [he,developingStep]
    group
  rw [hStep,developingStep,seamMap]
  simp only [mul_inv_rev,inv_inv,actual_side_reversal_inv_eq_self]

theorem graftKleinAtlas_pair_corners (g : GraftedData) {v w : GraftVertex g} {j k : Fin 3}
    (h : graftPaired g v j w k) (d : Deck (canonicalGraftGroup g)) :
    let X := graftKleinAtlasCorner g (v,d)
    let Y := graftKleinAtlasCorner g (w,d)
    X j = Y (k+1) ∧ X (j+1) = Y k ∧
      0 < orient (X j) (X (j+1)) (X (j+2)) ∧ orient (X j) (X (j+1)) (Y (k+2)) < 0 := by
  intro X Y
  let S := graftKleinChart g (v,d)
  let T := graftKleinChart g (w,d)
  let r := graftCentre g v j + graftCentre g w k
  have hChange := graftChart_pair_transition g h
  have hE : (QuotientGroup.mk (T*sideFrameSL k) : PSL2) =
      QuotientGroup.mk (S*sideFrameSL j*reversalSL r) := by
    simp only [S,T,QuotientGroup.mk_mul,graftKleinChart_mk]
    change (d : PSL2) * (canonicalGraftAtlas g).chart w * sideFrame k =
      (d : PSL2) * (canonicalGraftAtlas g).chart v * sideFrame j * reversal r
    rw [hChange]
    dsimp only [r]
    group
  exact klein_seam_corners_of_transition S T j k r hE

private theorem graftPaired_corner_decorated (g : GraftedData) {v w : GraftVertex g}
    {j k : Fin 3} (h : graftPaired g v j w k) :
    (j ≠ 2 ∨ ¬graftLeaf g v) ∧ ((j+1) ≠ 2 ∨ ¬graftLeaf g v) := by
  constructor
  · by_cases hj : j = 2
    · refine Or.inr (fun hv => ?_)
      have hz := graftLeaf_paired_side_zero g hv h
      rw [hj] at hz
      exact (by decide : (2 : Fin 3) ≠ 0) hz
    · exact Or.inl hj
  · by_cases hj : j+1 = 2
    · refine Or.inr (fun hv => ?_)
      have hz := graftLeaf_paired_side_zero g hv h
      exact (by decide : (0 : Fin 3)+1 ≠ 2) (hz ▸ hj)
    · exact Or.inl hj

theorem graftKleinAtlas_pair_weights (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) {v w : GraftVertex g} {j k : Fin 3}
    (h : graftPaired g v j w k) (d : Deck (canonicalGraftGroup g)) :
    let S := graftKleinChart g (v,d)
    let T := graftKleinChart g (w,d)
    graftOriginKleinWeight g v S j = graftOriginKleinWeight g w T (k+1) ∧
    graftOriginKleinWeight g v S (j+1) = graftOriginKleinWeight g w T k := by
  intro S T
  let r := graftCentre g v j + graftCentre g w k
  let z := S • sidePoint j 0
  have hEq : z = T • sidePoint k (r - 0) := by
    dsimp only [z,S,T]
    rw [←mk_smul,←mk_smul,graftKleinChart_mk,graftKleinChart_mk,mul_smul,mul_smul]
    exact congrArg ((d : PSL2) • ·) ((canonicalGraftAtlas g).edge_match v w j k 0 h)
  have hLeft : S⁻¹ • z = sidePoint j 0 := inv_smul_smul _ _
  have hRight : T⁻¹ • z = sidePoint k (r - 0) := by rw [hEq,inv_smul_smul]
  obtain ⟨hV₀,hV₁⟩ := graftPaired_corner_decorated g h
  obtain ⟨hW₀,hW₁⟩ := graftPaired_corner_decorated g (graftPaired_symm g v w j k h)
  have hp := graftKleinAtlas_pair_corners g h d
  have hLevels := graftPaired_endpoint_inverseHeights g hP hC h 0
  exact ⟨graftOriginKleinWeight_eq_of_common g hP hC v w S T j (k+1) hV₀ hW₁ z hp.1
      (by rw [hLeft,hRight]; exact hLevels.1),
    graftOriginKleinWeight_eq_of_common g hP hC v w S T (j+1) k hV₁ hW₀ z hp.2.1
      (by rw [hLeft,hRight]; exact hLevels.2)⟩

theorem graftKleinAtlas_pair_plane_difference (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) {v w : GraftVertex g} {j k : Fin 3}
    (h : graftPaired g v j w k) (d : Deck (canonicalGraftGroup g)) (r q : ℂ) :
    let S := graftKleinChart g (v,d)
    let T := graftKleinChart g (w,d)
    let P := graftOriginKleinPlane g v S
    let Q := graftOriginKleinPlane g w T
    let G := graftKleinCorner S
    orient (G j) (G (j+1)) r ≠ 0 →
      Q q - P q = ((Q r - P r)/orient (G j) (G (j+1)) r) * orient (G j) (G (j+1)) q := by
  intro S T P Q G hArea
  let H := graftKleinCorner T
  have hCorner := graftKleinAtlas_pair_corners g h d
  have hWeight := graftKleinAtlas_pair_weights g hP hC h d
  have hG (i : Fin 3) : P (G i) = graftOriginKleinWeight g v S i :=
    graftOriginKleinPlane_eval g v S i
  have hH (i : Fin 3) : Q (H i) = graftOriginKleinWeight g w T i :=
    graftOriginKleinPlane_eval g w T i
  have h₀ : P (G j) = Q (G j) := by
    rw [hG,show G j = H (k+1) from hCorner.1,hH,hWeight.1]
  have h₁ : P (G (j+1)) = Q (G (j+1)) := by
    rw [hG,show G (j+1) = H k from hCorner.2.1,hH,hWeight.2]
  exact kleinTrianglePlane_seam_difference (G j) (G (j+1)) r hArea
    (G 0) (G 1) (G 2) (H 0) (H 1) (H 2)
    (graftOriginKleinWeight g v S 0) (graftOriginKleinWeight g v S 1)
    (graftOriginKleinWeight g v S 2)
    (graftOriginKleinWeight g w T 0) (graftOriginKleinWeight g w T 1)
    (graftOriginKleinWeight g w T 2)
    h₀ h₁ q

end WP.V5.Brownian.BC.GraftDeterministic

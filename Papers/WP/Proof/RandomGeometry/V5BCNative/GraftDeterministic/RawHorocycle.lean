import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Sides
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCarrier.LocalData
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicSites

/-! Actual corner heights and original graft seam labels in the common
root-patch scale, independent of any finite or infinite quotient realization. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot StarPrefixCarrier CyclicReroot RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local

theorem graftLambdas_positive (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (j : Fin 3) :
    0 < graftLambdas g v j := by
  rcases v with i | ⟨p,w⟩
  · exact vertexLambdas_positive _ hP _ _
  · exact mul_pos (Real.exp_pos _) (vertexLambdas_positive _ (hC p) _ _)

private theorem firstChild_incomingLambda (g : GraftedData) (p : BlackPort g.patch) :
    vertexLambdas (g.children p) (firstChildVertex g p).val 0 = 1 := by
  rw [vertexLambdas_zero]
  change Real.exp (0/2) = 1
  rw [zero_div,Real.exp_zero]

theorem graftPaired_graftLambdas (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) {v w : GraftVertex g} {j k : Fin 3}
    (h : graftPaired g v j w k) : graftLambdas g v j = graftLambdas g w k := by
  have hAtPort (p : BlackPort g.patch) (i : InteriorIndex g.patch) (j : Fin 3)
      (h : Paired (patchCode g) (patchVertex g i) j (blackStub g p) 0) :
      graftLambdas g (.inl i) j = graftLambdas g (.inr ⟨p,firstChildVertex g p⟩) 0 := by
    change vertexLambdas (patchCode g) (patchVertex g i) j =
      incomingLambda (patchCode g) (blackStub g p) *
        vertexLambdas (g.children p) (firstChildVertex g p).val 0
    rw [firstChild_incomingLambda,mul_one,←vertexLambdas_zero]
    exact actual_Paired_lambda _ hP _ _ _ _ h
  rcases h with ⟨i,l,rfl,rfl,h⟩ | ⟨p,a,b,rfl,rfl,h⟩ |
    ⟨p,i,rfl,rfl,rfl,h⟩ | ⟨p,i,rfl,rfl,rfl,h⟩
  · exact actual_Paired_lambda _ hP _ _ _ _ h
  · exact congrArg (fun L => incomingLambda (patchCode g) (blackStub g p) * L)
      (actual_Paired_lambda _ (hC p) _ _ _ _ h)
  · exact hAtPort p i j h
  · exact (hAtPort p i k h).symm

private theorem code_sideCentre_eq (c : Code) (v : Vertex c) (j : Fin 3)
    (hj : IsLeaf c v → j = 0) :
    sideCentre (vertexLambdas c v) j = vertexCentre c v j := by
  cases hV : vertexAngles c v with
  | some ab => simp only [vertexCentre,hV]
  | none =>
    obtain rfl := hj hV
    simp [vertexCentre,sideCentre,horocycleData,vertexLambdas,hV]

private theorem graft_sideCentre_eq (g : GraftedData) (hC : ∀ p, ValidCode (g.children p))
    (v : GraftVertex g) (j : Fin 3) (hj : graftLeaf g v → j = 0) :
    sideCentre (graftLambdas g v) j = graftCentre g v j := by
  rcases v with i | ⟨p,w⟩
  · exact code_sideCentre_eq _ _ _ hj
  · change sideCentre (scaleTriple (incomingLambda (patchCode g) (blackStub g p))
      (vertexLambdas (g.children p) w.val)) j = vertexCentre (g.children p) w.val j
    have hs : 0 < incomingLambda (patchCode g) (blackStub g p) := Real.exp_pos _
    rw [sideCentre_scale _ _ hs (vertexLambdas_positive _ (hC p) _)]
    exact code_sideCentre_eq _ _ _ hj

/-- At a cubic, the exact graft side center is read from its three raw lambdas. -/
theorem graftCubic_sideCentre (g : GraftedData) (hC : ∀ p, ValidCode (g.children p))
    (v : GraftVertex g) (hv : ¬graftLeaf g v) (j : Fin 3) :
    graftCentre g v j = sideCentre (graftLambdas g v) j :=
  (graft_sideCentre_eq g hC v j (fun h => (hv h).elim)).symm

/-- The reciprocal height in an original corner frame with the actual
root-patch scale attached to that corner. -/
def graftCornerInverseHeight (g : GraftedData) (v : GraftVertex g) (i : Fin 3) (z : ℍ) : ℝ :=
  cubicOriginHeight (graftLambdas g v) i / ((cubicOriginFrame i)⁻¹ • z).im

/-- Both physical endpoint height values agree across the original sewn
seam in its reversed parameter, with no quotient geometry assumption. -/
theorem graftPaired_endpoint_inverseHeights (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) {v w : GraftVertex g} {j k : Fin 3}
    (h : graftPaired g v j w k) (t : ℝ) :
    let s := graftCentre g v j + graftCentre g w k - t
    graftCornerInverseHeight g v j (sidePoint j t) =
      graftCornerInverseHeight g w (k+1) (sidePoint k s) ∧
    graftCornerInverseHeight g v (j+1) (sidePoint j t) =
      graftCornerInverseHeight g w k (sidePoint k s) := by
  intro s
  have hNear := cubicOriginHeight_side_levels (graftLambdas g v)
    (graftLambdas_positive g hP hC v) j t
  have hFar := cubicOriginHeight_side_levels (graftLambdas g w)
    (graftLambdas_positive g hP hC w) k s
  dsimp only at hNear hFar
  rw [graft_sideCentre_eq g hC v j (fun hv => graftLeaf_paired_side_zero g hv h)] at hNear
  rw [graft_sideCentre_eq g hC w k (fun hw => graftLeaf_paired_side_zero g hw
    (graftPaired_symm g v w j k h))] at hFar
  have hL := graftPaired_graftLambdas g hP hC h
  constructor
  · unfold graftCornerInverseHeight
    rw [hNear.1,hFar.2,hL]
    congr 2
    dsimp only [s]
    ring
  · unfold graftCornerInverseHeight
    rw [hNear.2,hFar.1,hL]
    congr 2
    dsimp only [s]
    ring

theorem graftLambdas_leaf_constant (g : GraftedData) (v : GraftVertex g)
    (hv : graftLeaf g v) (i : Fin 3) : graftLambdas g v i = graftLambdas g v 0 := by
  rcases v with j | ⟨p,v⟩
  · change vertexAngles (patchCode g) (patchVertex g j) = none at hv
    simp [graftLambdas,vertexLambdas,hv]
  · change vertexAngles (g.children p) v.val = none at hv
    simp [graftLambdas,vertexLambdas,hv]

/-- The two corresponding corner heights are identical at every original
leaf fold in the same raw scale. -/
theorem graftFold_endpoint_inverseHeights (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (hv : graftLeaf g v) (t : ℝ) :
    graftCornerInverseHeight g v 1 (sidePoint 1 t) =
      graftCornerInverseHeight g v 0 (sidePoint 2 (-t)) ∧
    graftCornerInverseHeight g v 2 (sidePoint 1 t) =
      graftCornerInverseHeight g v 2 (sidePoint 2 (-t)) := by
  let L := graftLambdas g v
  have hL : ∀ j, 0 < L j := graftLambdas_positive g hP hC v
  have h1 : L 1 = L 0 := graftLambdas_leaf_constant g v hv 1
  have h2 : L 2 = L 0 := graftLambdas_leaf_constant g v hv 2
  have hDen : (horocycleData L).1 = (horocycleData L).2.1 := by simp [horocycleData,h1,h2]
  have hRight := cubicOriginHeight_model_ratios L hL (sidePoint 1 t)
  have hLeft := cubicOriginHeight_model_ratios L hL (sidePoint 2 (-t))
  constructor
  · unfold graftCornerInverseHeight
    change _ = cubicOriginHeight L 0 / ((cubicOriginFrame 0)⁻¹ • sidePoint 2 (-t)).im
    rw [hRight.2.1,hLeft.1,hDen]
    simp [sidePoint]
  · unfold graftCornerInverseHeight
    rw [hRight.2.2,hLeft.2.2]
    simp [sidePoint]

/-- The inverse height at the opposite corner has a positive lower bound
on the entire original side. -/
theorem graftCornerInverseHeight_opposite_lower (g : GraftedData)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (v : GraftVertex g) (j : Fin 3) :
    ∃ m > 0, ∀ t : ℝ, m ≤ graftCornerInverseHeight g v (j+2) (sidePoint j t) := by
  let L := graftLambdas g v
  let d := horocycleData L
  have hL : ∀ j, 0 < L j := graftLambdas_positive g hP hC v
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  have hd0 : 0 < d.1 := by dsimp only [d,horocycleData]; positivity
  have hd1 : 0 < d.2.1 := by dsimp only [d,horocycleData]; positivity
  have hd2 : 0 < d.2.2 := by dsimp only [d,horocycleData]; positivity
  fin_cases j
  · refine ⟨d.2.2,hd2,?_⟩
    intro t
    change d.2.2 ≤ cubicOriginHeight L 2 / ((cubicOriginFrame 2)⁻¹ • sidePoint 0 t).im
    rw [(cubicOriginHeight_model_ratios L hL (sidePoint 0 t)).2.2]
    apply (le_div_iff₀ (sidePoint 0 t).im_pos).mpr
    have hIm : (sidePoint 0 t).im ≤ 1 := by
      change Real.exp t / (1+Real.exp (2*t)) ≤ 1
      rw [two_mul,Real.exp_add,div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (Real.exp t - 1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hIm hd2.le
  · refine ⟨d.1⁻¹,inv_pos.mpr hd0,?_⟩
    intro t
    change d.1⁻¹ ≤ cubicOriginHeight L 0 / ((cubicOriginFrame 0)⁻¹ • sidePoint 1 t).im
    rw [(cubicOriginHeight_model_ratios L hL (sidePoint 1 t)).1]
    change d.1⁻¹ ≤ (1^2 + (Real.exp t)^2) / (d.1 * Real.exp t)
    apply (le_div_iff₀ (mul_pos hd0 (Real.exp_pos t))).mpr
    rw [←mul_assoc,inv_mul_cancel₀ hd0.ne',one_mul]
    nlinarith [sq_nonneg (Real.exp t - 1)]
  · refine ⟨d.2.1⁻¹,inv_pos.mpr hd1,?_⟩
    intro t
    change d.2.1⁻¹ ≤ cubicOriginHeight L 1 / ((cubicOriginFrame 1)⁻¹ • sidePoint 2 t).im
    rw [(cubicOriginHeight_model_ratios L hL (sidePoint 2 t)).2.1]
    change d.2.1⁻¹ ≤ ((0-1)^2 + (Real.exp (-t))^2) / (d.2.1 * Real.exp (-t))
    apply (le_div_iff₀ (mul_pos hd1 (Real.exp_pos (-t)))).mpr
    rw [←mul_assoc,inv_mul_cancel₀ hd1.ne',one_mul]
    nlinarith [sq_nonneg (Real.exp (-t) - 1)]

/-- The actual corner values are log-Lipschitz;
this estimate uses only the actual chart and calibrated horocycle. -/
theorem graftCornerLog_height_lipschitz (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (i : Fin 3) :
    LipschitzWith 1 (fun z : ℍ => Real.log (graftCornerInverseHeight g v i z)) := by
  have hL := graftLambdas_positive g hP hC v
  have hC' : 0 < cubicOriginHeight (graftLambdas g v) i := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    fin_cases i <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let A := (cubicOriginFrame i)⁻¹
  change dist (Real.log (cubicOriginHeight (graftLambdas g v) i / (A • x).im))
    (Real.log (cubicOriginHeight (graftLambdas g v) i / (A • y).im)) ≤ _
  rw [Real.log_div hC'.ne' (A • x).im_pos.ne',Real.log_div hC'.ne' (A • y).im_pos.ne',
    NNReal.coe_one,one_mul]
  have h := UpperHalfPlane.dist_log_im_le (A • y) (A • x)
  rw [(isometry_smul ℍ A).dist_eq,dist_comm y x] at h
  rw [Real.dist_eq,sub_sub_sub_cancel_left]
  exact h

end WP.V5.Brownian.BC.GraftDeterministic

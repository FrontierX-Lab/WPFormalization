import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawHorocycle
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftRealizationProposal.Objects

/-! Raw origin horocycle coordinates based at the actual developed
corners, with the exact horizontal offsets on every seam and leaf fold. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open VertexRoot CyclicReroot RootForestEdges RootForestGeometry GraftDeterministic
open GraftRealizationProposal SideDevelopment WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC.StarPrefixCarrier

/-- Horizontal coordinates in one original corner's decoration frame. -/
def originHorizontalTranslation (r : ℝ) : PSL2 := QuotientGroup.mk (unipotent r)

theorem originHorizontalTranslation_add (r s : ℝ) :
    originHorizontalTranslation (r+s) =
      originHorizontalTranslation r * originHorizontalTranslation s := by
  change QuotientGroup.mk (unipotent (r+s)) =
    QuotientGroup.mk (unipotent r) * QuotientGroup.mk (unipotent s)
  rw [←QuotientGroup.mk_mul]
  congr 1
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [unipotent,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem originHorizontalTranslation_zero : originHorizontalTranslation 0 = 1 := by
  change (QuotientGroup.mk (unipotent 0) : PSL2) = _
  rw [show unipotent (0:ℝ) = 1 by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [unipotent,Matrix.one_apply]]
  rfl

theorem originHorizontalTranslation_neg (r : ℝ) :
    originHorizontalTranslation (-r) = (originHorizontalTranslation r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [←originHorizontalTranslation_add,add_neg_cancel,originHorizontalTranslation_zero]

theorem originHorizontalTranslation_smul (r : ℝ) (z : ℍ) :
    originHorizontalTranslation r • z = r +ᵥ z := by
  rw [originHorizontalTranslation,mk_smul,unipotent_smul]

/-- The same raw decoration puts its chosen origin level at height one
in this affine horocycle frame. -/
def rawOriginCornerFrame (L : LambdaTriple) (j : Fin 3) : PSL2 :=
  cubicOriginFrame j * QuotientGroup.mk (diagonal (Real.log (cubicOriginHeight L j)))

def rawOriginCornerWidth (L : LambdaTriple) (j : Fin 3) : ℝ :=
  (cubicOriginHeight L j)⁻¹

private theorem origin_height_pos (L : LambdaTriple) (hL : ∀ j, 0 < L j) (j : Fin 3) :
    0 < cubicOriginHeight L j := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  fin_cases j <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity

theorem rawOriginCornerFrame_inv_coordinates (L : LambdaTriple) (hL : ∀ j, 0 < L j)
    (j : Fin 3) (z : ℍ) :
    ((rawOriginCornerFrame L j)⁻¹ • z).re =
      ((cubicOriginFrame j)⁻¹ • z).re / cubicOriginHeight L j ∧
    ((rawOriginCornerFrame L j)⁻¹ • z).im =
      ((cubicOriginFrame j)⁻¹ • z).im / cubicOriginHeight L j := by
  let F := cubicOriginFrame j
  let M := diagonal (Real.log (cubicOriginHeight L j))
  let Q := (rawOriginCornerFrame L j)⁻¹ • z
  have h : F⁻¹ • z = M • Q := by
    change _ = (QuotientGroup.mk M : PSL2) • Q
    dsimp only [Q,rawOriginCornerFrame,F,M]
    rw [mul_inv_rev,mul_smul,smul_inv_smul]
  have hp := origin_height_pos L hL j
  rw [h,diagonal_smul,UpperHalfPlane.pos_real_re,UpperHalfPlane.pos_real_im]
  change Q.re = Real.exp (Real.log (cubicOriginHeight L j)) * Q.re / cubicOriginHeight L j ∧
    Q.im = Real.exp (Real.log (cubicOriginHeight L j)) * Q.im / cubicOriginHeight L j
  rw [Real.exp_log hp]
  exact ⟨by field_simp [hp.ne'],by field_simp [hp.ne']⟩

private theorem cornerFrame_start_side (j : Fin 3) (s : ℝ) :
    (cubicOriginFrame j)⁻¹ • sidePoint j s = sidePoint 2 s := by
  rw [cubicOriginFrame_eq_sideFrame,←sideFrame_smul j s,inv_smul_smul]

private theorem cornerFrame_end_side (j : Fin 3) (s : ℝ) :
    (cubicOriginFrame (j+1))⁻¹ • sidePoint j s = sidePoint 1 s := by
  apply (MulAction.injective (cubicOriginFrame (j+1)))
  change cubicOriginFrame (j+1) • ((cubicOriginFrame (j+1))⁻¹ • sidePoint j s) =
    cubicOriginFrame (j+1) • sidePoint 1 s
  rw [smul_inv_smul]
  fin_cases j
  · change sidePoint 0 s = cubicOriginFrame 1 • sidePoint 1 s
    rw [show cubicOriginFrame 1 = (QuotientGroup.mk triangleCycleMatrix : PSL2) by
      simp [cubicOriginFrame],mk_smul]
    exact (planeTriangleCycle_side_one s).symm
  · exact (one_smul PSL2 (sidePoint 1 s)).symm
  · change sidePoint 2 s = cubicOriginFrame 0 • sidePoint 1 s
    rw [show cubicOriginFrame 0 = (QuotientGroup.mk triangleCycleMatrix : PSL2)^2 by
      simp [cubicOriginFrame],pow_two,mul_smul,mk_smul,mk_smul]
    change _ = planeTriangleCycle (planeTriangleCycle (sidePoint 1 s))
    rw [planeTriangleCycle_side_one,planeTriangleCycle_side_zero]

/-- In the same decorated corner, its incoming/outgoing vertical sides
are separated by the inverse raw horocycle height. -/
theorem rawOriginCornerFrame_start_re (L : LambdaTriple) (hL : ∀ j, 0 < L j)
    (j : Fin 3) (s : ℝ) : ((rawOriginCornerFrame L j)⁻¹ • sidePoint j s).re = 0 := by
  rw [(rawOriginCornerFrame_inv_coordinates L hL j _).1,cornerFrame_start_side]
  exact zero_div _

theorem rawOriginCornerFrame_end_re (L : LambdaTriple) (hL : ∀ j, 0 < L j)
    (j : Fin 3) (s : ℝ) :
    ((rawOriginCornerFrame L (j+1))⁻¹ • sidePoint j s).re = rawOriginCornerWidth L (j+1) := by
  rw [(rawOriginCornerFrame_inv_coordinates L hL (j+1) _).1,cornerFrame_end_side]
  exact one_div _

private theorem frame_translation_of_same_heights (A B : PSL2) (p : ℝ → ℍ)
    (hI : Function.Injective p) (a b : ℝ)
    (hA : ∀ s, (A⁻¹ • p s).re = a) (hB : ∀ s, (B⁻¹ • p s).re = b)
    (hY : ∀ s, (A⁻¹ • p s).im = (B⁻¹ • p s).im) :
    A⁻¹ * B = originHorizontalTranslation (a-b) := by
  have h (s : ℝ) : (A⁻¹ * B) • (B⁻¹ • p s) =
      originHorizontalTranslation (a-b) • (B⁻¹ • p s) := by
    rw [mul_smul,smul_inv_smul,originHorizontalTranslation_smul]
    apply UpperHalfPlane.ext_re_im
    · rw [UpperHalfPlane.vadd_re,hA,hB]
      ring
    · rw [UpperHalfPlane.vadd_im,hY]
  exact psl_eq_of_agree_two _ _ _ _
    (fun e => zero_ne_one (hI ((MulAction.injective B⁻¹) e))) (h 0) (h 1)

def graftRawOriginCornerFrame {g : GraftedData} (D : GraftDevelopingAtlas g)
    (v : GraftVertex g) (j : Fin 3) : PSL2 :=
  D.chart v * rawOriginCornerFrame (graftLambdas g v) j

/-- The actual paired sides exchange the two decorated corner frames,
with their exact horizontal coordinate displacements. -/
theorem graftRawOriginCornerFrame_seam {g : GraftedData} (D : GraftDevelopingAtlas g)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (v w : GraftVertex g) (j k : Fin 3) (h : graftPaired g v j w k) :
    (graftRawOriginCornerFrame D v j)⁻¹ * graftRawOriginCornerFrame D w (k+1) =
      originHorizontalTranslation (-rawOriginCornerWidth (graftLambdas g w) (k+1)) ∧
    (graftRawOriginCornerFrame D v (j+1))⁻¹ * graftRawOriginCornerFrame D w k =
      originHorizontalTranslation (rawOriginCornerWidth (graftLambdas g v) (j+1)) := by
  let p (s : ℝ) := D.chart v • sidePoint j s
  let a (s : ℝ) := graftCentre g v j + graftCentre g w k - s
  have hI : Function.Injective p :=
    (MulAction.injective (D.chart v)).comp (sidePoint_injective j)
  have hv (i : Fin 3) (s : ℝ) :
      (graftRawOriginCornerFrame D v i)⁻¹ • p s =
        (rawOriginCornerFrame (graftLambdas g v) i)⁻¹ • sidePoint j s := by
    unfold graftRawOriginCornerFrame p
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  have hw (i : Fin 3) (s : ℝ) :
      (graftRawOriginCornerFrame D w i)⁻¹ • p s =
        (rawOriginCornerFrame (graftLambdas g w) i)⁻¹ • sidePoint k (a s) := by
    rw [show p s = D.chart w • sidePoint k (a s) from D.edge_match _ _ _ _ _ h]
    unfold graftRawOriginCornerFrame
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  have hL := graftLambdas_positive g hP hC
  have hY (i l : Fin 3) (s : ℝ)
      (he : graftCornerInverseHeight g v i (sidePoint j s) =
        graftCornerInverseHeight g w l (sidePoint k (a s))) :
      ((graftRawOriginCornerFrame D v i)⁻¹ • p s).im =
        ((graftRawOriginCornerFrame D w l)⁻¹ • p s).im := by
    rw [hv,hw,(rawOriginCornerFrame_inv_coordinates _ (hL v) i _).2,
      (rawOriginCornerFrame_inv_coordinates _ (hL w) l _).2]
    exact (inv_div _ _).symm.trans
      ((congrArg Inv.inv he).trans (inv_div _ _))
  constructor
  · simpa only [zero_sub] using frame_translation_of_same_heights
      (graftRawOriginCornerFrame D v j) (graftRawOriginCornerFrame D w (k+1)) p hI
      0 (rawOriginCornerWidth (graftLambdas g w) (k+1))
      (fun s => by rw [hv,rawOriginCornerFrame_start_re _ (hL v)])
      (fun s => by rw [hw,rawOriginCornerFrame_end_re _ (hL w)])
      (fun s => hY _ _ s (graftPaired_endpoint_inverseHeights g hP hC h s).1)
  · simpa only [sub_zero] using frame_translation_of_same_heights
      (graftRawOriginCornerFrame D v (j+1)) (graftRawOriginCornerFrame D w k) p hI
      (rawOriginCornerWidth (graftLambdas g v) (j+1)) 0
      (fun s => by rw [hv,rawOriginCornerFrame_end_re _ (hL v)])
      (fun s => by rw [hw,rawOriginCornerFrame_start_re _ (hL w)])
      (fun s => hY _ _ s (graftPaired_endpoint_inverseHeights g hP hC h s).2)


/-- The original leaf fold identifies the two origin corner endpoint
coordinates at the literal width of the first corner. -/
theorem graftRawOriginCornerFrame_leaf {g : GraftedData} (D : GraftDevelopingAtlas g)
    (hP : ValidCode (patchCode g)) (hC : ∀ p, ValidCode (g.children p))
    (v : GraftVertex g) (hv : graftLeaf g v) :
    (graftRawOriginCornerFrame D v 1)⁻¹ * graftFoldGenerator D v *
      graftRawOriginCornerFrame D v 0 =
      originHorizontalTranslation (-rawOriginCornerWidth (graftLambdas g v) 0) := by
  let p (s : ℝ) := D.chart v • sidePoint 1 s
  let F := graftRawOriginCornerFrame D v 1
  let E := graftFoldGenerator D v * graftRawOriginCornerFrame D v 0
  have hI : Function.Injective p := (MulAction.injective (D.chart v)).comp (sidePoint_injective 1)
  have hLeaf (s : ℝ) : leafTranslation • sidePoint 2 (-s) = sidePoint 1 s := by
    change originHorizontalTranslation 1 • sidePoint 2 (-s) = _
    rw [originHorizontalTranslation_smul]
    apply UpperHalfPlane.ext_re_im
    · rw [UpperHalfPlane.vadd_re]
      norm_num [sidePoint]
    · rw [UpperHalfPlane.vadd_im]
      simp [sidePoint]
  have hF (s : ℝ) : F⁻¹ • p s = (rawOriginCornerFrame (graftLambdas g v) 1)⁻¹ • sidePoint 1 s := by
    dsimp only [F,p,graftRawOriginCornerFrame]
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  have hE (s : ℝ) :
      E⁻¹ • p s = (rawOriginCornerFrame (graftLambdas g v) 0)⁻¹ • sidePoint 2 (-s) := by
    have he : E • ((rawOriginCornerFrame (graftLambdas g v) 0)⁻¹ • sidePoint 2 (-s)) = p s := by
      dsimp only [E,p,graftRawOriginCornerFrame,graftFoldGenerator]
      simp only [mul_smul,smul_inv_smul,inv_smul_smul,hLeaf]
    rw [←he,inv_smul_smul]
  have hL := graftLambdas_positive g hP hC v
  have hY (s : ℝ) : (F⁻¹ • p s).im = (E⁻¹ • p s).im := by
    rw [hF,hE,(rawOriginCornerFrame_inv_coordinates _ hL 1 _).2,
      (rawOriginCornerFrame_inv_coordinates _ hL 0 _).2]
    exact (inv_div _ _).symm.trans
      ((congrArg Inv.inv (graftFold_endpoint_inverseHeights g hP hC v hv s).1).trans (inv_div _ _))
  have he := frame_translation_of_same_heights F E p hI 0
    (rawOriginCornerWidth (graftLambdas g v) 0)
    (fun s => by rw [hF,rawOriginCornerFrame_start_re _ hL])
    (fun s => by
      rw [hE]
      exact rawOriginCornerFrame_end_re _ hL 2 (-s)) hY
  rw [mul_assoc]
  simpa only [zero_sub] using he

end WP.V5.Brownian.BC.FiniteForestGeometry

import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedRedRadius
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginLeafHorocycleHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCutMidpoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedCornerOrder

/-! The exact top of the actual leaf horocycle at its own red-contour stop. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CyclicReroot
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint

private theorem folded_corner_inverse_lowLeft_sq (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    (((triangleCornerSL j)⁻¹) 1 0)^2 = 1 := by
  rcases hj with rfl | rfl <;> norm_num [triangleCornerSL,triangleCycleMatrix,pow_two,
    Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

/-- The actual highest point of a folded cusp horocycle in a chosen
root frame reading one of the two original decorated sites. -/
theorem actual_finite_folded_marked_canonical_top (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (w : Vertex (.inl t.val)) (hLeaf : IsLeaf (.inl t.val) w)
    (d : R.cusps.lift.group) (j : Fin 3) (hj : j = 0 ∨ j = 1) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(d:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (finiteOriginKleinTileCorner t R (w,1) j) = Complex.I →
    ∃ z : ℍ, z.re = finiteOriginKleinRootAbscissa S (finiteOriginKleinDualCenter t R (w,1)) ∧
      z.im = Real.exp (-incomingLabel (.inl t.val) w/2)/finiteOriginPeriod t R ∧
      ∃ i : Fin (t.val.1.numLeaves+1), (R.leafLabels i).val = w ∧
        projection Γ (P • z) ∈ cuspUnitHorocycle R.cusps ⟨i.val,by omega⟩ := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ P S hMark
  let Δ := R.cusps.lift.group
  let H := finiteOriginKleinTileCorner t R (w,1)
  let B := finiteOriginKleinChart t R w
  let U := S*B
  let E := U*triangleCornerSL j
  let L : LambdaTriple := fun b => finiteOriginScale t.val*vertexLambdas (.inl t.val) w b
  let L₀ := finiteOriginScale t.val*incomingLambda (.inl t.val) w
  have hLeaf' : vertexAngles (.inl t.val) w = none := hLeaf
  have hj' : j ≠ 2 := by rcases hj with h | h <;> rw [h] <;> decide
  obtain ⟨hLow,hSq⟩ := original_marked_corner_frame_upper t R w 1 d j (.inl hj') hMark
  have hE : E = (P⁻¹*(d:SL(2,ℝ)))*(↑(1:Δ):SL(2,ℝ))*B*triangleCornerSL j := by
    simp only [E,U,S,Subgroup.coe_one,mul_one]
  have hLow' : E 1 0 = 0 := by
    rw [hE]
    simpa only [Subgroup.coe_one,mul_one,one_mul] using hLow
  have hSq' : (E 1 1)^2 = cubicOriginHeight L j := by
    rw [hE]
    simpa only [Subgroup.coe_one,mul_one,one_mul] using hSq
  have hCoeff : U 1 0 = E 1 1 * ((triangleCornerSL j)⁻¹) 1 0 := by
    rw [show U = E*(triangleCornerSL j)⁻¹ by simp [E,mul_assoc]]
    change (E.val*((triangleCornerSL j)⁻¹).val) 1 0 = _
    simp [Matrix.mul_apply,Fin.sum_univ_two,hLow']
  have hL (b : Fin 3) : L b = L₀ := by simp [L,L₀,vertexLambdas,hLeaf']
  have hL₀ : 0 < L₀ := mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t) (Real.exp_pos _)
  have hSqrt : 0 < Real.sqrt (2:ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hHL : cubicOriginHeight L j = L₀/Real.sqrt 2 := by
    rcases hj with he | he
    · rw [he]
      change (Real.sqrt 2*L 1/(L 0*L 2))⁻¹ = _
      rw [hL 0,hL 1,hL 2]
      field_simp [hL₀.ne',hSqrt.ne']
    · rw [he]
      change (Real.sqrt 2*L 2/(L 0*L 1))⁻¹ = _
      rw [hL 0,hL 1,hL 2]
      field_simp [hL₀.ne',hSqrt.ne']
  have hCoeffSq : (U 1 0)^2 = L₀/Real.sqrt 2 := by
    rw [hCoeff,mul_pow,folded_corner_inverse_lowLeft_sq j hj,mul_one,hSq',hHL]
  have hU : U 1 0 ≠ 0 := fun h => (div_pos hL₀ hSqrt).ne' (by simpa only [h,zero_pow (by decide : 2 ≠ 0)] using hCoeffSq.symm)
  let y : ℍ := ⟨⟨-U 1 1/U 1 0,1⟩,one_pos⟩
  let z := U • y
  have hAxis : U 1 0*y.re+U 1 1 = 0 := by
    change U 1 0*(-U 1 1/U 1 0)+U 1 1 = 0
    field_simp [hU]
    ring
  have hzRe : z.re = U 0 0/U 1 0 := origin_cut_frame_re_on_axis U y hU hAxis
  have hzIm : z.im = Real.exp (-incomingLabel (.inl t.val) w/2)/finiteOriginPeriod t R := by
    change (U • y).im = _
    rw [folded_mobius_height,show y.im = 1 from rfl,mul_one,hAxis,zero_pow (by decide : 2≠0),zero_add,hCoeffSq]
    have hScale := (OriginLevelDictionary.actual_finiteOriginScale_positive t).ne'
    rw [show -incomingLabel (.inl t.val) w/2 = -(incomingLabel (.inl t.val) w/2) by ring,Real.exp_neg]
    change 1/(finiteOriginScale t.val * Real.exp (incomingLabel (.inl t.val) w/2)/Real.sqrt 2) =
      (Real.exp (incomingLabel (.inl t.val) w/2))⁻¹ / ((Real.sqrt 2/finiteOriginScale t.val)⁻¹)
    field_simp [hScale,hSqrt.ne',Real.exp_ne_zero _]
  have hCorner : finiteOriginKleinDualCenter t R (w,1) = H 2 := by
    have he := (actual_finite_atlas_plane_eq_dual_support t R (w,1)).2.2
    simpa only [hLeaf'] using he
  have hTopRe : finiteOriginKleinRootAbscissa S (H 2) = U 0 0/U 1 0 := by
    have hI : Complex.I ∈ Metric.closedBall (0:ℂ) 1 := by norm_num [Metric.mem_closedBall,dist_eq_norm]
    have hT : H 2 = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) Complex.I := by
      simp only [H,B,finiteOriginKleinTileCorner,Subgroup.coe_one,one_mul,triangleKleinCorner]
      rfl
    have hPole : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (H 2) = originKleinPole U⁻¹ := by
      rw [hT,←slKleinAction_mul_closed _ _ hI,originKleinPole_eq_actual_ideal_point,inv_inv]
    have hInv : U⁻¹ 1 0 ≠ 0 := by rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; exact neg_ne_zero.mpr hU
    unfold finiteOriginKleinRootAbscissa
    rw [hPole,originPole_abscissa_of_lower_ne U⁻¹ hInv,Matrix.SpecialLinearGroup.SL2_inv_expl]
    change -(U 0 0/(-(U 1 0))) = U 0 0/U 1 0
    rw [div_neg,neg_neg]
  refine ⟨z,?_,hzIm,?_⟩
  rw [hCorner,hTopRe]
  exact hzRe
  obtain ⟨i,hi⟩ := R.leafLabels.surjective ⟨w,hLeaf⟩
  have hi' : (R.leafLabels i).val = w := congrArg Subtype.val hi
  refine ⟨i,hi',?_⟩
  have hMove : P • z = d • (B • y) := by
    change P • (((P⁻¹*(d:SL(2,ℝ)))*B) • y) = (d:SL(2,ℝ)) • (B • y)
    simp only [mul_smul,smul_inv_smul]
  have hSame : projection Γ (P • z) = projection Γ (B • y) := by
    have he := WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ d (B • y)
    rw [←hMove] at he
    exact congrArg (liftForward Γ R.cusps.lift) he
  rw [hSame,←finite_leaf_actual_unit_horocycle t R i]
  refine ⟨y.re,?_⟩
  change projection Γ (R.geometry.atlas.chart (R.leafLabels i).val • y) = projection Γ (B • y)
  rw [hi',←finiteOriginKleinChart_mk t R w,mk_smul]

/-- At an ordinary folded stop, the literal labelled unit horocycle has
its highest point at the physical contour abscissa and the exact edge
radius. The result uses the marked deck element of this very visit. -/
theorem FiniteOriginIndexedRedVisit.folded_canonical_top {t : StrictFiniteTree 0}
    {R : FiniteRealization t.val} {q : List Bool × Bool} {l u : ℝ}
    (row : FiniteOriginIndexedRedVisit t R q l u) (hLeaf : IsLeaf (.inl t.val) row.child) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let P := finiteOriginUnitFrame t R
    ∃ z : ℍ, z.re = (if q.2 then u else l) ∧
      z.im = Real.exp (-incomingLabel (.inl t.val) row.child/2)/finiteOriginPeriod t R ∧
      ∃ i : Fin (t.val.1.numLeaves+1), (R.leafLabels i).val = row.child ∧
        projection Γ (P • z) ∈ cuspUnitHorocycle R.cusps ⟨i.val,by omega⟩ := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ P
  let Δ := R.cusps.lift.group
  let v := row.parent
  let w := row.child
  let k := tagParentSide q.1
  let G := finiteOriginKleinTileCorner t R (v,1)
  let H := finiteOriginKleinTileCorner t R (w,1)
  let j : Fin 3 := if q.2 then 0 else 1
  let S := P⁻¹*(row.deck:SL(2,ℝ))
  have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w k 0 row.adjacent
    (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) ((1:Δ):SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
  have h₀ : G k = H (0+1) := hSeam.1
  have h₁ : G (k+1) = H 0 := hSeam.2.1
  have hMark : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (H j) = Complex.I := by
    have h := row.mark
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S)
      (if q.2 then G (k+1) else G k) = Complex.I at h
    rw [h₀,h₁] at h
    by_cases he : q.2 = true
    · simpa only [j,he,ite_true] using h
    · simpa only [j,he,Bool.false_eq_true,ite_false,zero_add] using h
  have hj : j = 0 ∨ j = 1 := by
    by_cases he : q.2 = true <;> simp [j,he]
  obtain ⟨z,hx,hy,i,hi,hMem⟩ := actual_finite_folded_marked_canonical_top t R w hLeaf row.deck j hj hMark
  refine ⟨z,?_,hy,i,hi,hMem⟩
  rw [hx]
  by_cases h : q.2 = true
  · simpa only [h,ite_true] using row.end_eq.symm
  · simpa only [h,Bool.false_eq_true,ite_false] using row.start_eq.symm

/-- The first and last contour visits give the same exact highest point
readout for the implicit incoming root leaf at the ends of one period. -/
theorem FiniteOriginIndexedRedVisit.incoming_root_canonical_top {t : StrictFiniteTree 0}
    {R : FiniteRealization t.val} {q : List Bool × Bool} {l u : ℝ}
    (row : FiniteOriginIndexedRedVisit t R q l u) (hq : q.1 = []) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let P := finiteOriginUnitFrame t R
    ∃ z : ℍ, z.re = (if q.2 then l else u) ∧
      z.im = Real.exp (-incomingLabel (.inl t.val) row.child/2)/finiteOriginPeriod t R ∧
      ∃ i : Fin (t.val.1.numLeaves+1), (R.leafLabels i).val = row.parent ∧
        projection Γ (P • z) ∈ cuspUnitHorocycle R.cusps ⟨i.val,by omega⟩ := by
  intro Γ P
  let v := row.parent
  let j : Fin 3 := if q.2 then 1 else 0
  have hv : v.val = none := by simpa only [v,hq,tagParent] using row.parent_eq
  have hLeaf : IsLeaf (.inl t.val) v := by simp [IsLeaf,vertexAngles,hv]
  have hj : j = 0 ∨ j = 1 := by by_cases h : q.2 = true <;> simp [j,h]
  have hTag : tagParentSide q.1 = 0 := by simp [hq,tagParentSide]
  have hMark : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(row.deck:SL(2,ℝ))))
      (finiteOriginKleinTileCorner t R (v,1) j) = Complex.I := by
    have he := row.mark
    by_cases h : q.2 = true
    · simpa only [v,j,hTag,h,ite_true,zero_add] using he
    · simpa only [v,j,hTag,h,Bool.false_eq_true,ite_false] using he
  have hLabel : incomingLabel (.inl t.val) v = incomingLabel (.inl t.val) row.child := by
    have hw : row.child.val = some [] := hq ▸ row.child_eq
    simp [incomingLabel,hv,hw,trace]
  obtain ⟨z,hx,hy,i,hi,hMem⟩ := actual_finite_folded_marked_canonical_top t R v hLeaf row.deck j hj hMark
  refine ⟨z,?_,hy.trans (by rw [hLabel]),i,hi,hMem⟩
  rw [hx]
  by_cases h : q.2 = true
  · simpa only [h,ite_true] using row.start_eq.symm
  · simpa only [h,Bool.false_eq_true,ite_false] using row.end_eq.symm

end WP.V5.Brownian.BC

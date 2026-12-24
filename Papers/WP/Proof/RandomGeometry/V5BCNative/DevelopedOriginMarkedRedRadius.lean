import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSingleContourPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedContinuity

/-! The comparison circle for a marked physical visit has exactly the
radius prescribed by its actual signed edge label. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CyclicReroot VertexRoot
open WP.V5.Local WP.V5.Local.Representation

theorem original_marked_corner_frame_upper (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (d δ : R.cusps.lift.group)
    (j : Fin 3) (hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let P := finiteOriginUnitFrame t R
    let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
    let S := P⁻¹*(δ:SL(2,ℝ))
    let E := S*B*triangleCornerSL j
    let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (finiteOriginKleinTileCorner t R (v,d) j) = Complex.I →
    E 1 0 = 0 ∧ (E 1 1)^2 = cubicOriginHeight L j := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro P B S E L hMark
  let Δ := R.cusps.lift.group
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels i)
  let D := B*triangleCornerSL j
  let q := finiteOriginKleinTileCorner t R (v,d) j
  have hID : Complex.I ∈ Metric.closedBall (0:ℂ) 1 := by
    norm_num [Metric.mem_closedBall,dist_eq_norm]
  have hM : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ D) Complex.I = q := by
    rw [show D = B*triangleCornerSL j from rfl,slKleinAction_mul_closed _ _ hID,triangleCornerSL_klein_I]
    rfl
  have hLower : E 1 0 = 0 := by
    apply (kleinAction_I_iff_lower_zero E).mp
    rw [show E = S*D by simp only [E,D,mul_assoc],slKleinAction_mul_closed _ _ hID,hM]
    exact hMark
  refine ⟨hLower,?_⟩
  obtain ⟨a,ha⟩ := actual_finite_klein_decorated_corner_has_site t R v d j hj
  let M := A⁻¹*((a⁻¹ : Δ):SL(2,ℝ))
  change originKleinPole M = q at ha
  let z := D • UpperHalfPlane.I
  let h := 1/(M • z).im
  have hh : 0 < h := one_div_pos.mpr (M • z).im_pos
  have hSupport : originKleinSupportPlane z h q = originKleinDecoration M := by
    rw [←ha]
    exact (originKleinSupportPlane_eq_decoration_iff M z hh).mpr rfl
  have hWeight : finiteOriginKleinWeight t R q = originKleinDecoration M := by
    rw [←ha]
    exact finiteOriginKleinWeight_at_site t R a
  have he := actual_finite_origin_corner_plane_value t R v j hj (finiteOriginKleinChart t R v)
    (finiteOriginKleinChart_mk t R v) d z h
  change originKleinSupportPlane z h q = finiteOriginKleinWeight t R q *
    ((cubicOriginHeight L j/(D⁻¹ • z).im)/h) at he
  rw [show D⁻¹ • z = UpperHalfPlane.I from inv_smul_smul D _,UpperHalfPlane.I_im,div_one,
    hSupport,hWeight] at he
  have hH : h = cubicOriginHeight L j := by
    have H := mul_left_cancel₀ (originKleinDecoration_pos M).ne'
      ((mul_one (originKleinDecoration M)).trans he)
    simpa only [one_mul] using (eq_div_iff hh.ne').mp H
  have hFrame : (E • UpperHalfPlane.I).im = (M • z).im := by
    rw [show E • UpperHalfPlane.I = S • z by simp only [E,D,z,mul_smul]]
    apply actual_finite_marked_root_site_height t R a δ _ z
    rw [ha]
    exact hMark
  have hFormula : (E • UpperHalfPlane.I).im = 1/(E 1 1)^2 := by
    let g := Matrix.SpecialLinearGroup.mapGL ℝ E
    change (g • UpperHalfPlane.I).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    change |E.val.det| * (1:ℝ) / Complex.normSq ((E 1 0 : ℂ)*Complex.I + E 1 1) = _
    simp [E.property,hLower,Complex.normSq_ofReal,pow_two]
  change 1/(M • z).im = cubicOriginHeight L j at hH
  rw [←hFrame,hFormula] at hH
  simpa only [one_div,inv_inv] using hH

private theorem original_triangle_corner_pair_coefficient_sq (j : Fin 3) :
    (((triangleCornerSL (j+1))⁻¹ * triangleCornerSL j) 1 0)^2 = 1 := by
  fin_cases j <;> norm_num [triangleCornerSL,triangleCycleMatrix,pow_two,
    Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

/-- In any actual marked occurrence of the two original ideal sites of a
side, the reciprocal circle radius is the actual physical lambda length
of that side divided by `sqrt 2`. Arbitrary coherent marked lifts are
allowed, so the identity applies to the complete occupied arc windows. -/
theorem actual_finite_marked_red_circle_radius (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (d δ ε : R.cusps.lift.group)
    (j : Fin 3) (hj : j ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome)
    (hk : j+1 ≠ 2 ∨ (vertexAngles (.inl t.val) v).isSome) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G (j+1)) = Complex.I →
      |(T*S⁻¹) 1 0| = finiteOriginScale t.val*vertexLambdas (.inl t.val) v j/Real.sqrt 2 := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro P G S T hS hT
  let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
  let A := S*B*triangleCornerSL j
  let C := T*B*triangleCornerSL (j+1)
  let E := (triangleCornerSL (j+1))⁻¹ * triangleCornerSL j
  let N := T*S⁻¹
  let L : LambdaTriple := fun k => finiteOriginScale t.val*vertexLambdas (.inl t.val) v k
  obtain ⟨ha,hA⟩ := original_marked_corner_frame_upper t R v d δ j hj hS
  obtain ⟨hc,hC⟩ := original_marked_corner_frame_upper t R v d ε (j+1) hk hT
  change A 1 0 = 0 at ha
  change (A 1 1)^2 = cubicOriginHeight L j at hA
  change C 1 0 = 0 at hc
  change (C 1 1)^2 = cubicOriginHeight L (j+1) at hC
  have hN : N = C*E*A⁻¹ := by dsimp only [N,C,E,A]; group
  have hRow : N 1 0 = C 1 1*E 1 0*A 1 1 := by
    rw [hN]
    change (C.val*E.val*(A⁻¹).val) 1 0 = _
    simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two,ha,hc]
  have hL (k : Fin 3) : 0 < L k := mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
    (VertexRoot.vertexLambdas_positive (.inl t.val) t.property v k)
  have hr : 0 ≤ L j/Real.sqrt 2 := div_nonneg (hL j).le (Real.sqrt_nonneg _)
  change |N 1 0| = L j/Real.sqrt 2
  apply (sq_eq_sq₀ (abs_nonneg _) hr).mp
  rw [sq_abs,hRow,mul_pow,mul_pow,hA,hC,show (E 1 0)^2 = 1 from original_triangle_corner_pair_coefficient_sq j,mul_one,mul_comm]
  exact cubicOriginHeight_side_prod L hL j

private theorem inverse_low_left_abs (M : SL(2,ℝ)) : |M⁻¹ 1 0| = |M 1 0| := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  exact abs_neg _

/-- Both visits of the same real contour edge have the same circle
radius. The label is read from the child address of this exact row. -/
theorem FiniteOriginIndexedRedVisit.abs_companion_coeff {t : StrictFiniteTree 0}
    {R : FiniteRealization t.val} {q : List Bool × Bool} {l u : ℝ}
    (row : FiniteOriginIndexedRedVisit t R q l u) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    |row.toCompanion 1 0| = finiteOriginScale t.val * incomingLambda (.inl t.val) row.child / Real.sqrt 2 := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Δ := R.cusps.lift.group
  let j := tagParentSide q.1
  let v := row.parent
  let w := row.child
  let P := finiteOriginUnitFrame t R
  let G := finiteOriginKleinTileCorner t R (v,1)
  let H := finiteOriginKleinTileCorner t R (w,1)
  have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j 0 row.adjacent
    (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) (↑(1:Δ):SL(2,ℝ))
    (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
  have h₀ : G j = H (0+1) := hSeam.1
  have h₁ : G (j+1) = H 0 := hSeam.2.1
  have hMark := row.mark
  have hComp := row.companionMark
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(row.deck:SL(2,ℝ))))
    (if q.2 then G (j+1) else G j) = Complex.I at hMark
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P⁻¹*(row.companionDeck:SL(2,ℝ))))
    (if q.2 then G j else G (j+1)) = Complex.I at hComp
  rw [h₀,h₁] at hMark hComp
  let S := P⁻¹*(row.deck:SL(2,ℝ))
  let T := P⁻¹*(row.companionDeck:SL(2,ℝ))
  change |(T*S⁻¹) 1 0| = _
  rw [←vertexLambdas_zero (.inl t.val) w]
  by_cases he : q.2 = true
  · simp only [he,ite_true] at hMark hComp
    exact actual_finite_marked_red_circle_radius t R w 1 row.deck row.companionDeck 0
      (.inl (by decide)) (.inl (by decide)) hMark hComp
  · simp only [he,Bool.false_eq_true,ite_false] at hMark hComp
    have hInv : T*S⁻¹ = (S*T⁻¹)⁻¹ := by group
    rw [hInv,inverse_low_left_abs]
    exact actual_finite_marked_red_circle_radius t R w 1 row.companionDeck row.deck 0
      (.inl (by decide)) (.inl (by decide)) hComp hMark

/-- The true developed red graph on a complete visit stays below the
height determined by that visit's original label, including both of
its actual endpoints. -/
theorem FiniteOriginIndexedRedVisit.closed_window_red_height_le_label {t : StrictFiniteTree 0}
    {R : FiniteRealization t.val} {q : List Bool × Bool} {l u : ℝ}
    (row : FiniteOriginIndexedRedVisit t R q l u) (hN : 2 ≤ t.val.1.numLeaves)
    (hLU : l < u) (x : ℝ) (hx : x ∈ Icc l u) :
    originRedHeight R.cusps.lift.group (finiteOriginUnitFrame t R) x ≤
      Real.exp (-incomingLabel (.inl t.val) row.child / 2) / finiteOriginPeriod t R := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let H := originRedHeight R.cusps.lift.group (finiteOriginUnitFrame t R)
  let c := redArcPhysicalCenter row.toCompanion
  let r := 1/|row.toCompanion 1 0|
  let a := Real.arccos ((u-c)/r)
  let b := Real.arccos ((l-c)/r)
  obtain ⟨hr,_,_,_,hI,hShape⟩ := row.strip hN hLU
  change redArcAbscissas c r a b = Ioo l u at hI
  change EqOn H (redArcBottom c r) (redArcAbscissas c r a b) at hShape
  change 0 < r at hr
  rw [hI] at hShape
  have hOpen : Ioo l u ⊆ {x | H x ≤ r} := by
    intro y hy
    change H y ≤ r
    rw [hShape hy]
    change Real.sqrt (r^2-(y-c)^2) ≤ r
    exact (Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))).trans_eq (Real.sqrt_sq hr.le)
  have hClosed := closure_minimal hOpen
    (isClosed_le (continuous_finiteOriginRedBoundaryHeight t R) continuous_const)
  have hb : H x ≤ r := hClosed (by rwa [closure_Ioo hLU.ne])
  have he : r = Real.exp (-incomingLabel (.inl t.val) row.child/2) / finiteOriginPeriod t R := by
    dsimp only [r]
    rw [row.abs_companion_coeff]
    have hScale := (OriginLevelDictionary.actual_finiteOriginScale_positive t).ne'
    have hTwo := (Real.sqrt_pos.mpr (show (0:ℝ)<2 by norm_num)).ne'
    rw [show -incomingLabel (.inl t.val) row.child/2 = -(incomingLabel (.inl t.val) row.child/2) by ring,
      Real.exp_neg]
    change 1/(finiteOriginScale t.val * Real.exp (incomingLabel (.inl t.val) row.child/2)/Real.sqrt 2) =
      (Real.exp (incomingLabel (.inl t.val) row.child/2))⁻¹ / ((Real.sqrt 2/finiteOriginScale t.val)⁻¹)
    field_simp [hScale,hTwo,Real.exp_ne_zero _]
  exact hb.trans_eq he

end WP.V5.Brownian.BC

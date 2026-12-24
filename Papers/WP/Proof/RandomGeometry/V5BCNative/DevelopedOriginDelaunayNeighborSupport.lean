import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDelaunaySeamOrder

/-! The original lifted point of an adjacent cubic is strictly outside
the competing third site's nearer half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot SideDevelopment
open WP.V5.Local WP.V5.Local.Representation

/-- On the actual adjoining cubic center the third horocycle of the
parent has strictly larger reciprocal height than the shared origin site.
This is the local Delaunay comparison on the same developed atlas. -/
theorem actual_adjacent_cubic_origin_third_site_higher (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab)
    (hW : vertexAngles (.inl t.val) w = some ef) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (z y : ℍ)
    (hz : z.re = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.cos ab.2 ∧
      z.im = (Real.sin ab.1 / Real.sin (ab.1+ab.2))*Real.sin ab.2)
    (hy : y.re = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.cos ef.2 ∧
      y.im = (Real.sin ef.1 / Real.sin (ef.1+ef.2))*Real.sin ef.2) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let L : LambdaTriple := fun i => finiteOriginScale t.val * vertexLambdas (.inl t.val) v i
    let Z := R.geometry.atlas.chart w • y
    cubicOriginHeight L j / (((R.geometry.atlas.chart v*cubicOriginFrame j)⁻¹) • Z).im <
      cubicOriginHeight L (j+2) /
        (((R.geometry.atlas.chart v*cubicOriginFrame (j+2))⁻¹) • Z).im := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro L Z
  let P := R.geometry.atlas.chart v
  let D := P*sideFrame j
  let u := D⁻¹ • (P • z)
  let q := D⁻¹ • Z
  let h := cubicOriginHeight L (j+2)
  have hPos (i : Fin 3) : 0 < L i :=
    mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
      (vertexLambdas_positive (.inl t.val) t.property v i)
  have hHeight (i : Fin 3) : 0 < cubicOriginHeight L i := by
    have h0 := hPos 0
    have h1 := hPos 1
    have h2 := hPos 2
    fin_cases i <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity
  have hh : 0 < h := hHeight _
  have hPu : P • (sideFrame j • u) = P • z := by
    rw [←mul_smul,show P*sideFrame j = D from rfl,show u = D⁻¹ • (P • z) from rfl,smul_inv_smul]
  have hPq : P • (sideFrame j • q) = Z := by
    rw [←mul_smul,show P*sideFrame j = D from rfl,show q = D⁻¹ • Z from rfl,smul_inv_smul]
  have hRat (a : ℍ) (i : Fin 3) :
      cubicOriginHeight L i / (((P*cubicOriginFrame i)⁻¹) • (P • (sideFrame j • a))).im =
      cubicOriginHeight L i / ((cubicOriginFrame i)⁻¹ • (sideFrame j • a)).im := by
    rw [mul_inv_rev,mul_smul,inv_smul_smul]
  have hEqAtU : cubicOriginHeight L j = h*((u.re-1)^2+u.im^2) := by
    obtain ⟨g,z₀,hre,him,hg,hCorner⟩ :=
      actual_cubic_origin_equivalent_three_levels t R v ab hV
    have hz' : z = z₀ := UpperHalfPlane.ext (Complex.ext (hz.1.trans hre.symm) (hz.2.trans him.symm))
    have hEqual := (hCorner (P • z)).mpr (congrArg (fun z : ℍ => P • z) hz')
    have hLvl : cubicOriginHeight L j / (((P*cubicOriginFrame j)⁻¹) • (P • z)).im =
        h / (((P*cubicOriginFrame (j+2))⁻¹) • (P • z)).im := by
      change _ = cubicOriginHeight L (j+2) / (((P*cubicOriginFrame (j+2))⁻¹) • (P • z)).im
      rw [hg j (P • z),hg (j+2) (P • z),hEqual j,hEqual (j+2)]
    rw [←hPu,hRat u j,hRat u (j+2)] at hLvl
    have hr := cubicOriginHeight_relative_seam_ratios L j u
    rw [hr.1,hr.2] at hLvl
    exact mul_right_cancel₀ u.im_pos.ne' ((div_eq_div_iff u.im_pos.ne' u.im_pos.ne').mp hLvl)
  have hOrder := actual_adjacent_cubic_origin_seam_order t R v w ab ef hV hW j k hSide z y hz hy
  change u.re^2+u.im^2 = _ ∧ q.re^2+q.im^2 = _ ∧ q.re < u.re at hOrder
  have hStrict : (u.re-1)^2+u.im^2 < (q.re-1)^2+q.im^2 := by
    nlinarith only [hOrder.1,hOrder.2.1,hOrder.2.2]
  change cubicOriginHeight L j / (((P*cubicOriginFrame j)⁻¹) • Z).im <
    h / (((P*cubicOriginFrame (j+2))⁻¹) • Z).im
  rw [←hPq,hRat q j,hRat q (j+2)]
  have hr := cubicOriginHeight_relative_seam_ratios L j q
  rw [hr.1,hr.2,hEqAtU]
  exact (div_lt_div_iff_of_pos_right q.im_pos).mpr (mul_lt_mul_of_pos_left hStrict hh)

end WP.V5.Brownian.BC

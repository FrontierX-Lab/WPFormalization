import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSignedDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.CutMidpointProposal.PhysicalSide
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicSites

/-! The signed height on the actual finite surface is Lipschitz and is
bounded above on its entire incoming side by the physical midpoint level. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry VertexRoot CyclicReroot
open WP.V5.Local WP.V5.Local.Representation OriginCactusProposal CutMidpointProposal
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Stage1.CuspFourier

private theorem finite_origin_height_maximum (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (z : ℍ) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    ∃ u : ℍ, u ∈ originHeightCell Δ A ∧ z.im ≤ u.im ∧
      projection Γ ((QuotientGroup.mk A : PSL2) • u) = projection Γ ((QuotientGroup.mk A : PSL2) • z) := by
  intro Γ Δ i A
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let p := R.cusps.atlas.generator (R.cusps.labels i)
  obtain ⟨g,hg⟩ := exists_originSectionRegion_lift Δ A p
    (atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels i))
    (atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels i)) (A • z)
  let u := A⁻¹ • (g • (A • z))
  have hu : A • u = g • (A • z) := smul_inv_smul _ _
  refine ⟨u,?_,?_,?_⟩
  · intro b
    have h : inFrame A (b : SL(2,ℝ)) • u = A⁻¹ • (b • (A • u)) := by
      simp only [inFrame,mul_smul]
      rfl
    rw [h,hu]
    exact hg.2.1 b
  · have h := hg.2.1 g⁻¹
    rw [inv_smul_smul,inv_smul_smul] at h
    exact h
  · rw [mk_smul,mk_smul,hu]
    change projection Γ (((g : Δ) : SL(2,ℝ)) • (A • z)) = _
    rw [←lift_action Γ R.cusps.lift g]
    exact projection_smul Γ (R.cusps.lift.equivalence g) (A • z)

/-- Any lift in the actual origin frame gives a signed height upper bound. -/
theorem actual_finiteSignedOriginDistance_le_neg_log_of_lift (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (x : GluedSurface (.inl t.val) R.geometry.regular.metric) (z : ℍ) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    R.geometry.isometry x = projection Γ ((QuotientGroup.mk A : PSL2) • z) →
    finiteSignedOriginDistance t.val R x ≤ -Real.log z.im := by
  intro Γ i A hz
  obtain ⟨u,hu,hHeight,hProj⟩ := finite_origin_height_maximum t R z
  rw [actual_finiteSignedOriginDistance_eq_log_height t R x u hu (hz.trans hProj.symm)]
  exact neg_le_neg (Real.log_le_log z.im_pos hHeight)

/-- The height difference is bounded by the original whole-surface distance. -/
theorem actual_finiteSignedOriginDistance_lipschitz (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) : LipschitzWith 1 (finiteSignedOriginDistance t.val R) := by
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let Δ := R.cusps.lift.group
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels i)
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
  let E := liftIsometryEquiv Γ R.cusps.lift R.geometry.orbitGeometry
  let h := finiteSignedOriginDistance t.val R
  have hLift (x : GluedSurface (.inl t.val) R.geometry.regular.metric) :
      ∃ u : ℍ, u ∈ originHeightCell Δ A ∧
        R.geometry.isometry x = projection Γ ((QuotientGroup.mk A : PSL2) • u) := by
    obtain ⟨z,hz⟩ := projection_surjective Γ (R.geometry.isometry x)
    let v := (QuotientGroup.mk A : PSL2)⁻¹ • z
    obtain ⟨u,hu,_,hQ⟩ := finite_origin_height_maximum t R v
    refine ⟨u,hu,?_⟩
    rw [hQ,show (QuotientGroup.mk A : PSL2) • v = z from smul_inv_smul _ _,hz]
  have hOneWay (x y : GluedSurface (.inl t.val) R.geometry.regular.metric) : h y-h x ≤ dist x y := by
    obtain ⟨u,hu,hX⟩ := hLift x
    obtain ⟨v,_,hY⟩ := hLift y
    let P := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
    obtain ⟨g,hDist⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.exists_dist_projection_eq Δ (A • u) (A • v)
    let w := A⁻¹ • (g • (A • v))
    have hw : A • w = g • (A • v) := smul_inv_smul _ _
    have hFw (z : ℍ) : E (P (A • z)) = projection Γ ((QuotientGroup.mk A : PSL2) • z) := by
      change projection Γ (A • z) = projection Γ _
      rw [mk_smul]
    have hW : R.geometry.isometry y = projection Γ ((QuotientGroup.mk A : PSL2) • w) := by
      rw [mk_smul,hw]
      change R.geometry.isometry y = projection Γ ((g : SL(2,ℝ)) • (A • v))
      rw [←lift_action Γ R.cusps.lift g]
      exact hY.trans (projection_smul Γ (R.cusps.lift.equivalence g) (A • v)).symm
    have hComp : dist u w = dist x y := by
      calc
        _ = dist (A • u) (A • w) := ((isometry_smul ℍ A).dist_eq _ _).symm
        _ = dist (P (A • u)) (P (A • v)) := by rw [hw]; exact hDist.symm
        _ = dist (E (P (A • u))) (E (P (A • v))) := (E.dist_eq _ _).symm
        _ = dist x y := by rw [hFw,hFw,←hX,←hY,R.geometry.isometry.dist_eq]
    have hUpper := actual_finiteSignedOriginDistance_le_neg_log_of_lift t R y w hW
    have hEq := actual_finiteSignedOriginDistance_eq_log_height t R x u hu hX
    have hLog := (le_abs_self (Real.log u.im-Real.log w.im)).trans
      (by simpa only [Real.dist_eq] using UpperHalfPlane.dist_log_im_le u w)
    change finiteSignedOriginDistance t.val R y-finiteSignedOriginDistance t.val R x ≤ _
    linarith only [hLog,hUpper,hEq,hComp]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  apply abs_le.mpr
  exact ⟨by linarith only [hOneWay x y],by simpa only [dist_comm] using hOneWay y x⟩

/-- Every point of an original incoming side has signed height at most
its physical side level. Both endpoint horocycles are used. -/
theorem actual_finite_incoming_side_origin_height_le (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val)) (s : ℝ) :
    finiteSignedOriginDistance t.val R
      (pieceMap (.inl t.val) R.geometry.regular.metric v (triangleSide 0 s)) ≤
      finitePhysicalEdgeLevel t.val R v := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels i)
  let P : PSL2 := QuotientGroup.mk A
  let L : LambdaTriple := fun k => finiteOriginScale t.val * vertexLambdas (.inl t.val) v k
  let c := sideCentre L 0
  let r := L 0/Real.sqrt 2
  let x := pieceMap (.inl t.val) R.geometry.regular.metric v (triangleSide 0 s)
  let z := R.geometry.atlas.chart v • sidePoint 0 s
  have hL (k : Fin 3) : 0 < L k := mul_pos (OriginLevelDictionary.actual_finiteOriginScale_positive t)
    (vertexLambdas_positive (.inl t.val) t.property v k)
  have hr : 0 < r := div_pos (hL 0) (Real.sqrt_pos.mpr (by norm_num))
  have hLocal := cubicOriginHeight_side_levels L hL 0 s
  have hFor (j : Fin 3) (hj : j ≠ 2) (d : ℝ) (hd : d ≤ 0)
      (hLev : cubicOriginHeight L j / ((cubicOriginFrame j)⁻¹ • sidePoint 0 s).im = r*Real.exp d) :
      finiteSignedOriginDistance t.val R x ≤ Real.log r := by
    obtain ⟨a,ha⟩ := actual_finite_origin_site_in_deck_orbit t R v j (Or.inl hj)
    let u := (P⁻¹*(a : PSL2)⁻¹) • z
    have hu : R.geometry.isometry x = projection Γ (P • u) := by
      rw [R.geometry.onPieces v (triangleSide 0 s)]
      change projection Γ z = projection Γ (P • ((P⁻¹*(a:PSL2)⁻¹) • z))
      rw [mul_smul,smul_inv_smul]
      exact (projection_smul Γ a⁻¹ z).symm
    have hu₀ := actual_finiteSignedOriginDistance_le_neg_log_of_lift t R x u hu
    have hHeight : 1/u.im = r*Real.exp d := by
      change 1/((P⁻¹*(a : PSL2)⁻¹) • z).im = _
      rw [←ha z,show z = R.geometry.atlas.chart v • sidePoint 0 s from rfl,
        mul_inv_rev,mul_smul,inv_smul_smul]
      exact hLev
    refine hu₀.trans ?_
    rw [←Real.log_inv,←one_div,hHeight]
    exact Real.log_le_log (by positivity) (by
      have hExp := Real.exp_le_exp.mpr hd
      rw [Real.exp_zero] at hExp
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hExp hr.le)
  have h : finiteSignedOriginDistance t.val R x ≤ Real.log r := by
    rcases le_total c s with h | h
    · exact hFor 1 (by decide) (c-s) (sub_nonpos.mpr h) hLocal.2
    · exact hFor 0 (by decide) (s-c) (sub_nonpos.mpr h) hLocal.1
  exact h.trans_eq (actual_incoming_side_level t.val R v)

end WP.V5.Brownian.BC

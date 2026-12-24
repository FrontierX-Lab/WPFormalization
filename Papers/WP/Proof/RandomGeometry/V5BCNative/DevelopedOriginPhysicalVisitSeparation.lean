import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDistinctDualEdges
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootCornerPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedPeriod

/-! The original root period separates the open visits of the original
finite blue tree in the actual surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel

/-- Coinciding root abscissas modulo the true unit period identify the
two root lifts by the corresponding primitive deck translation. -/
theorem actual_finite_root_red_lift_period_identifies (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (p δ ε : R.cusps.lift.group)
    (hp : p ∈ primitiveParabolics R.cusps.lift.group)
    (hP : inFrame (finiteOriginUnitFrame t R) p = unipotent 1 ∨
      inFrame (finiteOriginUnitFrame t R) p = -unipotent 1)
    (x y : ℍ) (m : ℤ) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    S • x ∈ frontier (originHeightCell Δ P) →
    T • y ∈ frontier (originHeightCell Δ P) →
    (T • y).re = (S • x).re+(m:ℝ) →
    ε • y = (p^m*δ) • x := by
  intro Δ P S T hx hy hre
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  rw [frontier_originHeightCell_eq_red_graph Δ P p hp hP] at hx hy
  have him : (T • y).im = (S • x).im := by
    change (S • x).im = originRedHeight Δ P (S • x).re at hx
    change (T • y).im = originRedHeight Δ P (T • y).re at hy
    rw [hy,hx,hre,originRedHeight_int_periodic Δ P p hp hP]
  have hShift : T • y = (m:ℝ) +ᵥ (S • x) := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change (T • y).re = ((m:ℝ) +ᵥ (S • x)).re
      simpa only [UpperHalfPlane.vadd_re,add_comm] using hre
    · change (T • y).im = ((m:ℝ) +ᵥ (S • x)).im
      simpa only [UpperHalfPlane.vadd_im] using him
  have hP₀ : P • (T • y) = (ε:SL(2,ℝ)) • y := by
    dsimp only [T]
    rw [mul_smul,smul_inv_smul]
  have hP₁ : P • (S • x) = (δ:SL(2,ℝ)) • x := by
    dsimp only [S]
    rw [mul_smul,smul_inv_smul]
  have hPow := framed_parabolic_zpow P p 1 hP m (S • x)
  rw [mul_one,hP₁,←hShift,hP₀] at hPow
  change (ε:SL(2,ℝ)) • y = ((p^m*δ:Δ):SL(2,ℝ)) • x
  simpa only [Subgroup.coe_mul,Subgroup.coe_zpow,mul_smul] using hPow.symm

/-- At an open point, equality of two physical root abscissas modulo
one forces the same original ordinary atlas seam, the same point of that
seam, and the same original marked corner. In particular it excludes
both overlap of two different visits and periodic self-overlap. -/
theorem actual_finite_open_marked_red_visits_period_separate (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w v' w' : Vertex (.inl t.val)) (j k j' k' : Fin 3)
    (hS : AdjacentSides (.inl t.val) v j w k)
    (hS' : AdjacentSides (.inl t.val) v' j' w' k')
    (d δ ε : R.cusps.lift.group) (x y : ℍ) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (m : ℤ) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let U (r s : Vertex (.inl t.val)) :=
      {z : ℍ | klein z ∈ segment ℝ (finiteOriginKleinDualCenter t R (r,d))
          (finiteOriginKleinDualCenter t R (s,d)) ∧
        klein z ≠ finiteOriginKleinDualCenter t R (r,d) ∧
        klein z ≠ finiteOriginKleinDualCenter t R (s,d)}
    x ∈ U v w → y ∈ U v' w' →
    S • x ∈ frontier (originHeightCell Δ P) →
    T • y ∈ frontier (originHeightCell Δ P) →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) a = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) b = Complex.I →
    (T • y).re = (S • x).re+(m:ℝ) →
    v = v' ∧ w = w' ∧ x = y ∧ a = b ∧ (δ = ε → m = 0) := by
  intro Δ P S T U hx hy hxRed hyRed hA hB hre
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨p,hp,hP⟩ := finiteOriginUnitFrame_primitive t R
  have hAction := actual_finite_root_red_lift_period_identifies t R p δ ε hp hP x y m hxRed hyRed hre
  let π := OrbitSurface.projection Δ
  have hProj : π x = π y := by
    have h := congrArg π hAction
    simp only [π,OrbitSurface.projection_smul] at h
    exact h.symm
  obtain ⟨rfl,rfl⟩ := actual_finite_open_ordinary_edges_same_quotient_identify t R hN
    v w v' w' j k j' k' hS hS' d d x y hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2 hProj
  have hXY : x = y := actual_finite_open_ordinary_dual_edge_projection_injective t R hN v w j k hS d hx hy hProj
  have hEq : ε = p^m*δ := IsCancelSMul.right_cancel ε (p^m*δ) x (by simpa only [←hXY] using hAction)
  let N := inFrame P ((p^m:Δ):SL(2,ℝ))
  have hNT : T = N*S := by
    change P⁻¹*(ε:SL(2,ℝ)) = _
    rw [hEq]
    simp only [N,S,inFrame,Subgroup.coe_mul]
    group
  have hNS (z : ℍ) : N • z = (m:ℝ) +ᵥ z := by
    have h := framed_parabolic_zpow P p 1 hP m z
    rw [mul_one] at h
    change (P⁻¹*((p^m:Δ):SL(2,ℝ))*P) • z = _
    rw [mul_smul,mul_smul,Subgroup.coe_zpow,h,inv_smul_smul]
  have hNI : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ N) Complex.I = Complex.I := by
    apply (kleinAction_origin_fixed_iff_top_height_double N).mpr
    rw [hNS,hNS,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_im]
    norm_num [UpperHalfPlane.I_im]
  have ha' : a ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using ha.le
  have hb' : b ∈ closedBall (0:ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hb.le
  have hTA : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) a = Complex.I := by
    rw [hNT,slKleinAction_mul_closed _ _ ha',hA,hNI]
  refine ⟨rfl,rfl,hXY,kleinAction_injOn_closedDisk _ ha' hb' (hTA.trans hB.symm),?_⟩
  intro he
  change ((P⁻¹*(ε:SL(2,ℝ))) • y).re = ((P⁻¹*(δ:SL(2,ℝ))) • x).re+(m:ℝ) at hre
  rw [←hXY,←he] at hre
  have hZero : (m:ℝ) = 0 := by linarith only [hre]
  exact_mod_cast hZero

end WP.V5.Brownian.BC

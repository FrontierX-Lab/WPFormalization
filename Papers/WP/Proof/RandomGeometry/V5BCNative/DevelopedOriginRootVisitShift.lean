import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOpenMarkedWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginVisitEndpointCoordinate

/-! Shifting a true root visit uses a literal power of its original
primitive deck element, and preserves the marked endpoint. -/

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

/-- The exact shift of any true marked frame is the same original
primitive deck power and keeps all its marked ideal sites. -/
theorem finiteOrigin_marked_frame_int_shift_on_closed_disk (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (p δ : R.cusps.lift.group) (m : ℤ)
    (hP : inFrame (finiteOriginUnitFrame t R) p = unipotent 1 ∨
      inFrame (finiteOriginUnitFrame t R) p = -unipotent 1) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*((p^m*δ:Δ):SL(2,ℝ))
    (∀ z : ℍ, T • z = (m:ℝ) +ᵥ (S • z)) ∧
    ∀ q ∈ closedBall (0:ℂ) 1, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) q = Complex.I →
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I := by
  intro Δ P S T
  let M := inFrame P ((p^m:Δ):SL(2,ℝ))
  have hFrame : T = M*S := by
    simp only [T,M,S,inFrame,Subgroup.coe_mul]
    group
  have hTrans (z : ℍ) : M • z = (m:ℝ) +ᵥ z := by
    have h := framed_parabolic_zpow P p 1 hP m z
    rw [mul_one] at h
    change (P⁻¹*((p^m:Δ):SL(2,ℝ))*P) • z = _
    rw [mul_smul,mul_smul,Subgroup.coe_zpow,h,inv_smul_smul]
  refine ⟨fun z => ?_,fun q hQ hS => ?_⟩
  · rw [hFrame,mul_smul,hTrans]
  · have hM : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ M) Complex.I = Complex.I := by
      apply (kleinAction_origin_fixed_iff_top_height_double M).mpr
      rw [hTrans,hTrans,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_im]
      norm_num [UpperHalfPlane.I_im]
    rw [hFrame,slKleinAction_mul_closed _ _ hQ,hS,hM]

/-- The exact shift of any true marked frame is the same original
primitive deck power and keeps all its marked ideal sites. -/
theorem finiteOrigin_marked_frame_int_shift (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (p δ : R.cusps.lift.group) (m : ℤ)
    (hP : inFrame (finiteOriginUnitFrame t R) p = unipotent 1 ∨
      inFrame (finiteOriginUnitFrame t R) p = -unipotent 1) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*((p^m*δ:Δ):SL(2,ℝ))
    (∀ z : ℍ, T • z = (m:ℝ) +ᵥ (S • z)) ∧
    ∀ q : ℂ, ‖q‖ = 1 → kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) q = Complex.I →
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I := by
  intro Δ P S T
  obtain ⟨hAct,hIdeal⟩ := finiteOrigin_marked_frame_int_shift_on_closed_disk t R p δ m hP
  refine ⟨hAct,fun q hQ => hIdeal q ?_⟩
  simpa only [mem_closedBall,dist_zero_right] using hQ.le

/-- The occupied open window of an actual marked edge shifts by the
corresponding genuine period, with its original edge and point intact. -/
theorem finiteOrigin_occupied_visit_window_int_shift (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (d p δ : R.cusps.lift.group)
    (hp : p ∈ primitiveParabolics R.cusps.lift.group)
    (hP : inFrame (finiteOriginUnitFrame t R) p = unipotent 1 ∨
      inFrame (finiteOriginUnitFrame t R) p = -unipotent 1) (m : ℤ) (a b : ℝ) :
    finiteOriginOpenVisitOccupied t R v w d δ a b →
      finiteOriginOpenVisitOccupied t R v w d (p^m*δ) ((m:ℝ)+a) ((m:ℝ)+b) := by
  intro hOcc x hx
  let Δ := R.cusps.lift.group
  let P := finiteOriginUnitFrame t R
  let S := P⁻¹*(δ:SL(2,ℝ))
  let T := P⁻¹*((p^m*δ:Δ):SL(2,ℝ))
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  have hMid : x-(m:ℝ) ∈ Ioo a b := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  obtain ⟨z,hz,hRed,hRe⟩ := hOcc _ hMid
  have hShift : T • z = (m:ℝ) +ᵥ (S • z) :=
    (finiteOrigin_marked_frame_int_shift t R p δ m hP).1 z
  refine ⟨z,hz,?_,?_⟩
  · change T • z ∈ frontier (originHeightCell Δ P)
    rw [frontier_originHeightCell_eq_red_graph Δ P p hp hP] at hRed ⊢
    change (T • z).im = originRedHeight Δ P (T • z).re
    rw [hShift,UpperHalfPlane.vadd_im,UpperHalfPlane.vadd_re,add_comm (m:ℝ),
      originRedHeight_int_periodic Δ P p hp hP]
    exact hRed
  · change (T • z).re = x
    rw [hShift,UpperHalfPlane.vadd_re,show (S • z).re = x-(m:ℝ) from hRe]
    ring

/-- Two actual marked frames at the same finite endpoint with equal
real coordinates agree as deck lifts, so adjacent visits use the same
frame and angular value at their shared marked cubic corner. -/
theorem finiteOrigin_marked_root_lifts_eq_of_same_finite_endpoint (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (δ ε : R.cusps.lift.group) (q : ℂ) (hq : ‖q‖ = 1) (z : ℍ) :
    let P := finiteOriginUnitFrame t R
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) q = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) q = Complex.I →
    (S • z).re = (T • z).re → δ = ε := by
  intro P S T hS hT hre
  let Δ := R.cusps.lift.group
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨n,hn⟩ := actual_finite_root_lifts_same_corner_differ_by_period t R δ ε q hq hS hT
  rw [hn z,UpperHalfPlane.vadd_re] at hre
  have hn₀ : (n:ℝ) = 0 := by linarith only [hre]
  have hEq : S • z = T • z := by rw [hn z,hn₀,zero_vadd]
  have h := congrArg (fun x : ℍ => P • x) hEq
  change P • ((P⁻¹*(δ:SL(2,ℝ))) • z) = P • ((P⁻¹*(ε:SL(2,ℝ))) • z) at h
  simp only [mul_smul,smul_inv_smul] at h
  exact IsCancelSMul.right_cancel δ ε z h

/-- A shared finite dual vertex and its actual marked abscissa identify
the incoming and outgoing period-aligned lifts at that vertex. -/
theorem finiteOrigin_marked_root_lifts_eq_of_same_cubic_abscissa (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val))
    (d δ ε : R.cusps.lift.group) (j : Fin 3) (z : ℍ)
    (hz : finiteOriginKleinDualCenter t R (v,d) = klein z) :
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let T := P⁻¹*(ε:SL(2,ℝ))
    let q := finiteOriginKleinDualCenter t R (v,d)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I →
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G j) = Complex.I →
    finiteOriginKleinRootAbscissa S q = finiteOriginKleinRootAbscissa T q → δ = ε := by
  intro P G S T q hS hT hre
  change finiteOriginKleinRootAbscissa S (finiteOriginKleinDualCenter t R (v,d)) =
     finiteOriginKleinRootAbscissa T (finiteOriginKleinDualCenter t R (v,d)) at hre
  rw [hz,finiteOriginKleinRootAbscissa_finite,finiteOriginKleinRootAbscissa_finite] at hre
  exact finiteOrigin_marked_root_lifts_eq_of_same_finite_endpoint t R δ ε (G j)
    (finiteOriginKleinTileCorner_norm t R (v,d) j) z hS hT hre

end WP.V5.Brownian.BC

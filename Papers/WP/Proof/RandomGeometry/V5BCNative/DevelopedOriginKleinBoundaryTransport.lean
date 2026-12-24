import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinCubicTransport

/-! The complete boundary decoration transforms projectively under an
actual marked-origin isometry, including the other cusps' zero weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private theorem origin_relative_frame_height (B : SL(2, ℝ)) (hB : B 1 0 = 0) (z : ℍ) :
    (B • z).im = z.im / (B 1 1) ^ 2 := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ B
  change (G • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change |B.val.det| * z.im /
    Complex.normSq ((B 1 0 : ℂ) * (z : ℂ) + (B 1 1 : ℂ)) = _
  rw [B.property,abs_one,one_mul,hB]
  simp [Complex.normSq_ofReal,pow_two]

set_option maxHeartbeats 1050000 in
-- The all-site comparison carries the same relative cusp-frame scale.
/-- The exact boundary weights of two original finite realizations
transform by the projective denominator and one origin cusp gauge. -/
theorem actual_origin_boundary_weight_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z)) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let j : Fin (s.val.1.numLeaves+2) := ⟨s.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let C' := S.cusps.atlas.scaling (S.cusps.labels j)
    let A' := Matrix.SpecialLinearGroup.mapGL ℝ A
    kleinAction A' (originKleinPole C⁻¹) = originKleinPole C'⁻¹ →
    ∃ α : ℝ, 0 < α ∧ ∀ q ∈ closedBall (0 : ℂ) 1,
      kleinActionDenom A' q * finiteOriginKleinWeight s S (kleinAction A' q) =
        2 * α * finiteOriginKleinWeight t R q := by
  intro i j C C' A' hOrigin
  let Δ := R.cusps.lift.group
  let Δ' := S.cusps.lift.group
  let B := C'⁻¹ * A * C
  let M (a : Δ) := C⁻¹ * ((a⁻¹ : Δ) : SL(2, ℝ))
  let N (b : Δ') := C'⁻¹ * ((b⁻¹ : Δ') : SL(2, ℝ))
  let α := ((B 1 1) ^ 2)⁻¹
  have hB : B 1 0 = 0 := actual_origin_upper_frame_of_ideal_transport C C' A hOrigin
  have hD := B.det_coe
  rw [Matrix.det_fin_two] at hD
  change B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 at hD
  have hB1 : B 1 1 ≠ 0 := by
    intro h
    norm_num [hB,h] at hD
  have hα : 0 < α := inv_pos.mpr (sq_pos_of_ne_zero hB1)
  have hAct (a : Δ) (x : ℍ) : (N (e a) * A) • x = B • (M a • x) := by
    unfold N
    rw [mul_smul,mul_smul,←map_inv,he]
    have hz : B * M a = C'⁻¹ * A * ((a⁻¹ : Δ) : SL(2, ℝ)) := by unfold B M; group
    simpa only [mul_smul] using
      (show (C'⁻¹ * A * ((a⁻¹ : Δ) : SL(2, ℝ))) • x = B • (M a • x) by rw [←hz,mul_smul])
  have hSites (a : Δ) :
      originKleinPole (N (e a)) = kleinAction A' (originKleinPole (M a)) ∧
      kleinActionDenom A' (originKleinPole (M a)) * originKleinDecoration (N (e a)) =
        2 * α * originKleinDecoration (M a) := by
    let U := N (e a) * A
    have hScaled (x : ℍ) : α / (U • x).im = 1 / (M a • x).im := by
      change α / ((N (e a) * A) • x).im = _
      rw [hAct,origin_relative_frame_height B hB]
      change ((B 1 1) ^ 2)⁻¹ / ((M a • x).im / (B 1 1) ^ 2) = _
      field_simp [hB1,(M a • x).im_pos.ne']
    obtain ⟨hPole,hDec⟩ := originKleinPole_eq_of_scaled_height (M a) U hα hScaled
    have hFrame : U * A⁻¹ = N (e a) := by unfold U; group
    refine ⟨?_,?_⟩
    · rw [←hFrame,originKleinPole_precompose,←hPole]
    · have h := originKleinDecoration_precompose A U
      rw [←hPole,hFrame,hDec] at h
      simpa only [mul_assoc] using h
  refine ⟨α,hα,?_⟩
  intro q hq
  by_cases h : ∃ a : Δ, originKleinPole (M a) = q
  · obtain ⟨a,rfl⟩ := h
    obtain ⟨hPole,hDec⟩ := hSites a
    rw [←hPole,finiteOriginKleinWeight_at_site,finiteOriginKleinWeight_at_site]
    exact hDec
  · have hOff : ∀ a : Δ, originKleinPole (M a) ≠ q := fun a ha => h ⟨a,ha⟩
    have hOff' : ∀ b : Δ', originKleinPole (N b) ≠ kleinAction A' q := by
      intro b hb
      obtain ⟨a,rfl⟩ := e.surjective b
      rw [(hSites a).1] at hb
      have ha : originKleinPole (M a) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall,dist_zero_right,originKleinPole_norm]
      exact hOff a (kleinAction_injOn_closedDisk A' ha hq hb)
    have hW : finiteOriginKleinWeight t R q = 0 :=
      originKleinBoundaryWeight_off_sites Δ C q hOff
    have hW' : finiteOriginKleinWeight s S (kleinAction A' q) = 0 :=
      originKleinBoundaryWeight_off_sites Δ' C' _ hOff'
    rw [hW,hW',mul_zero,mul_zero]

end WP.V5.Brownian.BC

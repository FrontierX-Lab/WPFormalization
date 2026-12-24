import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginMarkedFoldedVisits

/-! The initial and terminal old-root visits have the canonical zero
phase in the original root frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

open Set hiding diagonal
open Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.Representation

private theorem originKleinPole_eq_neg_I_of_lower_right_zero (A : SL(2,ℝ))
    (hc : A 1 0 ≠ 0) (hd : A 1 1 = 0) : originKleinPole A = -Complex.I := by
  let c := A 1 0
  let d := A 1 1
  apply Complex.ext
  · change -2*c*d/(c^2+d^2) = -Complex.I.re
    have hd' : d = 0 := hd
    simp [hd',Complex.I_re]
  · change (d^2-c^2)/(c^2+d^2) = -Complex.I.im
    have hd' : d = 0 := hd
    have hC : c^2 ≠ 0 := pow_ne_zero _ hc
    rw [hd']
    simp [hC]

/-- The left site of the folded root chart maps to infinity in the
literal unit cusp frame, and the old cusp maps to the zero abscissa. -/
theorem finiteOrigin_original_old_root_corner_frame (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    let P := finiteOriginUnitFrame t R
    let v := (R.leafLabels 0).val
    let G := finiteOriginKleinTileCorner t R (v,1)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (G 0) = Complex.I ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (G 2) = -Complex.I := by
  intro P v G
  let A := finiteOriginKleinChart t R v
  have hRoot : v = rootVertex (.inl t.val) := R.rootLabel
  have hA : (QuotientGroup.mk A : PSL2) = QuotientGroup.mk (1:SL(2,ℝ)) := by
    rw [finiteOriginKleinChart_mk,hRoot,R.geometry.atlas.root_chart]
    rfl
  have hG (j : Fin 3) : G j = triangleKleinCorner j := by
    have hj : triangleKleinCorner j ∈ closedBall (0:ℂ) 1 := by
      simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm j).le
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((1:SL(2,ℝ))*A)) (triangleKleinCorner j) = _
    rw [one_mul,slKleinAction_eq_of_mk_eq_closed A 1 hA hj,map_one,kleinAction_one_closed hj]
  let L := Real.log (finiteOriginPeriod t R)
  have hP : P = oldOpeningOriginFrame⁻¹*diagonal L := rfl
  have hIp : P⁻¹ = (diagonal L)⁻¹*oldOpeningOriginFrame := by
    rw [hP,mul_inv_rev,inv_inv]
  have hP₀ : P 1 0 ≠ 0 := by
    rw [hP]
    simp [oldOpeningOriginFrame,Matrix.SpecialLinearGroup.SL2_inv_expl,diagonal,
      Matrix.SpecialLinearGroup.diag2,Matrix.SpecialLinearGroup.diag2n,Matrix.mul_apply,
      Matrix.diagonal_apply,Real.exp_ne_zero]
  have hP₁ : P 1 1 = 0 := by
    rw [hP]
    simp [oldOpeningOriginFrame,Matrix.SpecialLinearGroup.SL2_inv_expl,diagonal,
      Matrix.SpecialLinearGroup.diag2,Matrix.SpecialLinearGroup.diag2n,Matrix.mul_apply,
      Matrix.diagonal_apply]
  have hI₀ : P⁻¹ 1 0 ≠ 0 := by
    rw [hIp]
    simp [oldOpeningOriginFrame,Matrix.SpecialLinearGroup.SL2_inv_expl,diagonal,Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n,Matrix.mul_apply,Fin.sum_univ_two,
      Real.exp_ne_zero]
  have hI₁ : P⁻¹ 1 1 = 0 := by
    rw [hIp]
    simp [oldOpeningOriginFrame,Matrix.SpecialLinearGroup.SL2_inv_expl,diagonal,Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n,Matrix.mul_apply,Fin.sum_univ_two]
  have h₀ := originKleinPole_eq_neg_I_of_lower_right_zero P hP₀ hP₁
  have h₁ := originKleinPole_eq_neg_I_of_lower_right_zero P⁻¹ hI₀ hI₁
  rw [originKleinPole_eq_actual_ideal_point] at h₀ h₁
  rw [inv_inv] at h₁
  have hI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_zero_right]
  have hInv := kleinAction_inv_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ P) hI
  rw [h₁,←map_inv] at hInv
  rw [hG 0,hG 2]
  exact ⟨hInv,h₀⟩

/-- Every root lift marked by the genuine outgoing site of the old fold
gives the same zero phase modulo the actual unit period. -/
theorem actual_finite_old_root_marked_fold_phase_integer (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (w : Vertex (.inl t.val)) (k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) (R.leafLabels 0).val 0 w k ∨
      AdjacentSides (.inl t.val) w k (R.leafLabels 0).val 0)
    (ab : ℝ × ℝ) (hw : vertexAngles (.inl t.val) w = some ab)
    (δ : R.cusps.lift.group) (y : ℍ)
    (hy : finiteOriginKleinDualCenter t R (w,1) = klein y) :
    let P := finiteOriginUnitFrame t R
    let v := (R.leafLabels 0).val
    let G := finiteOriginKleinTileCorner t R (v,1)
    let S := P⁻¹*(δ:SL(2,ℝ))
    let q := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 2)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G 0) = Complex.I →
    ∃ n : ℤ, q.re/(1-q.im) = n := by
  intro P v G S q hS
  let H := finiteOriginKleinTileCorner t R (w,1)
  let T := P⁻¹*((1:R.cusps.lift.group):SL(2,ℝ))
  let E := klein ⁻¹' segment ℝ (klein y) (G 2)
  have hG : G 0 = H (k+1) := by
    rcases hSide with h | h
    · exact (actual_finite_klein_seam_corners R.geometry.atlas v w 0 k h
        (finiteOriginKleinChart t R v) (finiteOriginKleinChart t R w) 1
        (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)).1
    · exact (actual_finite_klein_seam_corners R.geometry.atlas w v k 0 h
        (finiteOriginKleinChart t R w) (finiteOriginKleinChart t R v) 1
        (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)).2.1.symm
  obtain ⟨hT₀,hT₁⟩ := finiteOrigin_original_old_root_corner_frame t R
  have hTI : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 0) = Complex.I := by
    simpa only [T,Subgroup.coe_one,mul_one] using hT₀
  have hQ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 2) = -Complex.I := by
    simpa only [T,Subgroup.coe_one,mul_one] using hT₁
  have hHs : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (H (k+1)) = Complex.I :=
    (congrArg _ hG.symm).trans hS
  have hHt : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (H (k+1)) = Complex.I :=
    (congrArg _ hG.symm).trans hTI
  obtain ⟨_,_,_,_,hSlt,_,_,hSim,_⟩ :=
    actual_finite_folded_marked_root_visit_intervals t R hN 0 w k hSide ab hw 1 δ y hy hHs
  obtain ⟨_,_,_,_,hTlt,_,_,hTim,_⟩ :=
    actual_finite_folded_marked_root_visit_intervals t R hN 0 w k hSide ab hw 1 1 y hy hHt
  have hZero :
      let p := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (G 2)
      p.re/(1-p.im) = 0 := by
    change _ = 0
    rw [hQ]
    simp
  have hTlt' : (T • y).re < 0 := hZero ▸ hTlt
  have hTim' : (fun z : ℍ => (T • z).re) '' E = Ico (T • y).re 0 := hZero ▸ hTim
  obtain ⟨n,hn⟩ := actual_finite_root_lifts_same_corner_differ_by_period t R δ 1
    (G 0) (finiteOriginKleinTileCorner_norm t R (v,1) 0) hS hTI
  have hAb (z : ℍ) : (S • z).re = (n:ℝ)+(T • z).re := by rw [hn z,UpperHalfPlane.vadd_re]
  have hTranslation : (fun z : ℍ => (S • z).re) '' E = Ico (S • y).re (n:ℝ) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have h := hTim' ▸ Set.mem_image_of_mem (fun z : ℍ => (T • z).re) hz
      change _ ≤ (S • z).re ∧ (S • z).re < _
      rw [hAb z,hAb y]
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · intro hx
      have h : x-(n:ℝ) ∈ Ico (T • y).re 0 := by
        have hxy : (S • y).re ≤ x := hx.1
        rw [hAb y] at hxy
        exact ⟨by linarith only [hxy],by linarith only [hx.2]⟩
      rw [←hTim'] at h
      obtain ⟨z,hz,hx'⟩ := h
      refine ⟨z,hz,?_⟩
      change (T • z).re = x-(n:ℝ) at hx'
      change (S • z).re = x
      rw [hAb z,hx']
      ring
  let r := q.re/(1-q.im)
  have hC : (S • y).re < (n:ℝ) := by rw [hAb y]; linarith only [hTlt']
  have hI : Ico (S • y).re r = Ico (S • y).re (n:ℝ) := hSim.symm.trans hTranslation
  refine ⟨n,le_antisymm ?_ ?_⟩
  · by_contra! h₁
    have h := hI ▸ (show (n:ℝ) ∈ Ico (S • y).re r from ⟨hC.le,h₁⟩)
    exact lt_irrefl _ h.2
  · by_contra! h₁
    have h := hI.symm ▸ (show r ∈ Ico (S • y).re (n:ℝ) from ⟨hSlt.le,h₁⟩)
    exact lt_irrefl _ h.2

end WP.V5.Brownian.BC

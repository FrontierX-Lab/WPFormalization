import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginHorizontalDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedContinuity

/-! An original one-period point reaches either its actual red frontier
horizontally or the original root unit horocycle vertically. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem dist_lt_endpoint_of_mem_uIcc {a b x : ℝ} (hx : x ∈ uIcc a b) (hxb : x ≠ b) :
    dist a x < dist a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hx
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.1),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [lt_of_le_of_ne hx.2 hxb]
  · rw [uIcc_of_ge h] at hx
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.2),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [lt_of_le_of_ne hx.1 hxb.symm]

private theorem continuous_first_hit_in_period (f : ℝ → ℝ) (hf : Continuous f)
    (a h : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hA : f a ≤ h)
    (hex : ∃ b ∈ Icc (0:ℝ) 1, h ≤ f b) :
    ∃ b ∈ Icc (0:ℝ) 1, f b = h ∧ ∀ x ∈ uIcc a b, f x ≤ h := by
  let B := Icc (0:ℝ) 1 ∩ {x | h ≤ f x}
  have hB : IsCompact B := isCompact_Icc.inter_right (isClosed_le continuous_const hf)
  obtain ⟨w,hw,hW⟩ := hex
  obtain ⟨b,hb,hMin⟩ := hB.exists_isMinOn (f := dist a) ⟨w,hw,hW⟩
    (continuous_const.dist continuous_id).continuousOn
  have hIcc : uIcc a b ⊆ Icc (0:ℝ) 1 := ordConnected_Icc.uIcc_subset ha hb.1
  have hEq : f b = h := by
    refine le_antisymm ?_ hb.2
    by_contra! hLt
    have hConn : IsPreconnected (f '' uIcc a b) := isPreconnected_uIcc.image f hf.continuousOn
    have hIn : h ∈ f '' uIcc a b :=
      hConn.ordConnected.uIcc_subset (mem_image_of_mem _ left_mem_uIcc)
        (mem_image_of_mem _ right_mem_uIcc) (by rw [uIcc_of_le (hA.trans hLt.le)]; exact ⟨hA,hLt.le⟩)
    obtain ⟨c,hc,hcEq⟩ := hIn
    have hcB : c ∈ B := ⟨hIcc hc,hcEq.ge⟩
    have hcne : c ≠ b := by intro he; exact hLt.ne' (he ▸ hcEq)
    exact (dist_lt_endpoint_of_mem_uIcc hc hcne).not_ge (hMin hcB)
  refine ⟨b,hb.1,hEq,fun x hx => ?_⟩
  by_contra! hX
  have hxB : x ∈ B := ⟨hIcc hx,hX.le⟩
  have hxne : x ≠ b := by intro he; exact hX.ne' (he.symm ▸ hEq)
  exact (dist_lt_endpoint_of_mem_uIcc hx hxne).not_ge (hMin hxB)

/-- From any developed point below the root unit height, reach the true
red frontier or the root unit line within the original logarithmic
distance bound. This is uniform over the same completed surface. -/
theorem finiteOrigin_horizontal_reach_red_or_root_unit
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (p : ℍ)
    (hp : p.re ∈ Icc (0:ℝ) 1) (hpUnit : p.im ≤ 1) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    let H := originRedHeight R.cusps.lift.group P
    H p.re ≤ p.im →
      (∃ b : ℍ, b.re ∈ Icc (0:ℝ) 1 ∧ b.im = p.im ∧ b.im = H b.re ∧
        dist p b ≤ 2*Real.log (t.val.1.numLeaves:ℝ)+10) ∨
      (let b : ℍ := ⟨⟨p.re,1⟩,by norm_num⟩
       dist p b ≤ Real.log (2*Real.pi*(t.val.1.numLeaves:ℝ))) := by
  intro R P H hpH
  by_cases hHit : ∃ x ∈ Icc (0:ℝ) 1, p.im ≤ H x
  · left
    obtain ⟨x,hx,hHeight,hStay⟩ := continuous_first_hit_in_period H
      (continuous_finiteOriginRedBoundaryHeight t R) p.re p.im hp hpH hHit
    let b : ℍ := ⟨⟨x,p.im⟩,p.im_pos⟩
    refine ⟨b,hx,rfl,hHeight.symm,?_⟩
    exact finiteOrigin_horizontal_dist_le_paper_bound F t p b rfl hp hx hStay
  · right
    let b : ℍ := ⟨⟨p.re,1⟩,by norm_num⟩
    have h := finiteOrigin_horizontal_width_le_actual_area F t 0 1 p.im le_rfl le_rfl p.im_pos
      (fun x hx => le_of_lt (lt_of_not_ge (fun h => hHit ⟨x,⟨hx.1.le,hx.2.le⟩,h⟩)))
    change (1-0)/p.im ≤ 2*Real.pi*(t.val.1.numLeaves:ℝ) at h
    rw [sub_zero] at h
    have hLog := Real.log_le_log (one_div_pos.mpr p.im_pos) h
    rw [one_div,Real.log_inv] at hLog
    change dist p b ≤ _
    rw [UpperHalfPlane.dist_of_re_eq (show p.re = b.re from rfl),
      Real.dist_eq,show b.im = 1 from rfl,Real.log_one,sub_zero,
      abs_of_nonpos (Real.log_nonpos p.im_pos.le hpUnit)]
    exact hLog

/-- Every point of the closed period below the origin unit height reaches
the true red graph. In the high case, move above its attained maximum
and descend by at most the logarithm of the surface's exact area. -/
theorem finiteOrigin_horizontal_reach_actual_red
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (p : ℍ)
    (hp : p.re ∈ Icc (0:ℝ) 1) (hpUnit : p.im ≤ 1) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    let H := originRedHeight R.cusps.lift.group P
    H p.re ≤ p.im →
    ∃ b : ℍ, b.re ∈ Icc (0:ℝ) 1 ∧ b.im = H b.re ∧
      dist p b ≤ 2*Real.log (t.val.1.numLeaves:ℝ)+10+Real.log (2*Real.pi*(t.val.1.numLeaves:ℝ)) := by
  intro R P H hpH
  let N := (t.val.1.numLeaves:ℝ)
  let A := 2*Real.pi*N
  have hN : 1 ≤ N := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Nat.succ_le_of_lt t.val.1.numLeaves_pos)
    simpa only [Nat.cast_one] using h
  have hPi : 1 ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  have hArea : 1 ≤ A := by
    have h := mul_le_mul hPi hN zero_le_one ((zero_le_one : (0:ℝ) ≤ 1).trans hPi)
    simpa only [one_mul] using h
  have hLogA : 0 ≤ Real.log A := Real.log_nonneg hArea
  have hc : Continuous H := continuous_finiteOriginRedBoundaryHeight t R
  by_cases hHit : ∃ x ∈ Icc (0:ℝ) 1, p.im ≤ H x
  · obtain ⟨x,hx,hHeight,hStay⟩ := continuous_first_hit_in_period H hc p.re p.im hp hpH hHit
    let b : ℍ := ⟨⟨x,p.im⟩,p.im_pos⟩
    have hDist := finiteOrigin_horizontal_dist_le_paper_bound F t p b rfl hp hx hStay
    exact ⟨b,hx,hHeight.symm,hDist.trans (le_add_of_nonneg_right hLogA)⟩
  · have hBelow (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : H x < p.im :=
      lt_of_not_ge (fun he => hHit ⟨x,hx,he⟩)
    obtain ⟨u,hu,hMax⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_isMaxOn
      (f:=H) ⟨0,le_rfl,zero_le_one⟩ hc.continuousOn
    have hPos : 0 < H u := by
      by_contra! hn
      have hCut : 0 < 1/(2*A) := one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le hArea))
      have h := finiteOrigin_horizontal_width_le_actual_area F t 0 1 (1/(2*A))
        le_rfl le_rfl hCut (fun x hx => (hMax ⟨hx.1.le,hx.2.le⟩).trans (hn.trans hCut.le))
      change (1-0)/(1/(2*A)) ≤ A at h
      have h' : 2*A ≤ A := by simpa only [sub_zero,one_div,inv_inv] using h
      linarith only [h',hArea]
    let q : ℍ := ⟨⟨u,p.im⟩,p.im_pos⟩
    let b : ℍ := ⟨⟨u,H u⟩,hPos⟩
    have hHoriz := finiteOrigin_horizontal_dist_le_paper_bound F t p q rfl hp hu
      (fun x hx => (hBelow x (ordConnected_Icc.uIcc_subset hp hu hx)).le)
    have hInv := finiteOrigin_horizontal_width_le_actual_area F t 0 1 (H u)
      le_rfl le_rfl hPos (fun x hx => hMax ⟨hx.1.le,hx.2.le⟩)
    change (1-0)/H u ≤ A at hInv
    rw [sub_zero] at hInv
    have hLog := Real.log_le_log (one_div_pos.mpr hPos) hInv
    rw [one_div,Real.log_inv] at hLog
    have hVert : dist q b ≤ Real.log A := by
      have hGe : Real.log (H u) ≤ Real.log p.im := Real.log_le_log hPos (hBelow u hu).le
      have hPlog := Real.log_nonpos p.im_pos.le hpUnit
      rw [UpperHalfPlane.dist_of_re_eq (show q.re = b.re from rfl),Real.dist_eq,
        show q.im = p.im from rfl,show b.im = H u from rfl,abs_of_nonneg (sub_nonneg.mpr hGe)]
      linarith only [hPlog,hLog]
    refine ⟨b,hu,rfl,(dist_triangle p q b).trans ?_⟩
    exact add_le_add hHoriz hVert

end WP.V5.Brownian.BC

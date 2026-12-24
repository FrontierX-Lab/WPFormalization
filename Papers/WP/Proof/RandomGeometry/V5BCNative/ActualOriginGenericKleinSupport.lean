import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinIntrinsicRoof
import Mathlib.Topology.Semicontinuity.Basic

/-! At any point of an arbitrary actual marked cusp lift, the true
nearest height yields a supporting affine plane of the physical boundary
decoration. This construction starts before any finite tree is supplied. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The original nearest origin cusp on an arbitrary actual complete
lift is attained by a genuine translated cusp frame. -/
theorem actual_origin_reciprocal_height_minimum_attained (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (z : ℍ) :
    let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    ∃ a : Γ, ∀ b : Γ, 1 / (M a • z).im ≤ 1 / (M b • z).im := by
  intro M
  let w := P⁻¹ • z
  obtain ⟨a,ha⟩ := actual_origin_height_maximum_attained Γ P p hp hForm w
  have hAct (b : Γ) : M b • z = inFrame P ((b⁻¹ : Γ) : SL(2, ℝ)) • w := by
    simp only [M,w,inFrame,mul_smul,smul_inv_smul]
  refine ⟨a⁻¹,fun b => one_div_le_one_div_of_le (M b • z).im_pos ?_⟩
  rw [hAct,hAct,inv_inv]
  exact ha b⁻¹

/-- At every actual upper half-plane point there is a positive true
support plane dominating the full origin-decorated ideal circle and
touching at least one original origin-site pole. -/
theorem actual_origin_boundary_support_at_every_point (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (z : ℍ) :
    let W := originKleinBoundaryWeight Γ P
    let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    ∃ a : Γ,
      let h := 1 / (M a • z).im
      let X := originKleinSupportPlane z h
      0 < h ∧
      (∀ q : ℂ, ‖q‖ = 1 → W q ≤ X q) ∧
      W (originKleinPole (M a)) = X (originKleinPole (M a)) := by
  intro W M
  obtain ⟨a,ha⟩ := actual_origin_reciprocal_height_minimum_attained Γ P p hp hForm z
  let h := 1 / (M a • z).im
  let X := originKleinSupportPlane z h
  have hh : 0 < h := one_div_pos.mpr (M a • z).im_pos
  refine ⟨a,hh,?_,?_⟩
  · intro q hq
    by_cases hs : ∃ b : Γ, originKleinPole (M b) = q
    · obtain ⟨b,rfl⟩ := hs
      change originKleinBoundaryWeight Γ P (originKleinPole (M b)) ≤ X (originKleinPole (M b))
      rw [originKleinBoundaryWeight_at_site Γ P p hp hForm b]
      exact (originKleinDecoration_le_support_iff _ z hh).mpr (ha b)
    · change originKleinBoundaryWeight Γ P q ≤ X q
      rw [originKleinBoundaryWeight_off_sites Γ P q (fun b hb => hs ⟨b,hb⟩)]
      exact (originKleinSupportPlane_pos z hh q hq.le).le
  · change originKleinBoundaryWeight Γ P (originKleinPole (M a)) = X (originKleinPole (M a))
    rw [originKleinBoundaryWeight_at_site Γ P p hp hForm a]
    dsimp only [X,originKleinSupportPlane,h]
    have he := (eq_div_iff (originKleinDecoration_pos (M a)).ne').mp
      (origin_horocycle_inverse_height_klein (M a) z)
    symm
    exact (div_eq_iff hh.ne').mpr (he.symm.trans (mul_comm _ _))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Left multiplication by a true period of the physical marked cusp
preserves the actual ideal pole of its translated frame. -/
theorem actual_origin_pole_eq_of_left_cusp_period (P : SL(2, ℝ)) (p : Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (a b : Γ) (n : ℤ) (hb : b = p ^ n * a) :
    originKleinPole (P⁻¹ * (b : SL(2, ℝ))) = originKleinPole (P⁻¹ * (a : SL(2, ℝ))) := by
  let A := P⁻¹ * (a : SL(2, ℝ))
  let B := P⁻¹ * (b : SL(2, ℝ))
  have hZ (x : ℍ) : (B • x).im = (A • x).im := by
    let y := A • x
    have hx : P • y = (a : SL(2, ℝ)) • x := by simp only [y,A,mul_smul,smul_inv_smul]
    have hN := framed_parabolic_zpow P p 1 hForm n y
    rw [mul_one,hx] at hN
    change (((p : SL(2, ℝ)) ^ n) • ((a : SL(2, ℝ)) • x)) =
      P • ((n : ℝ) +ᵥ y) at hN
    change ((P⁻¹ * (b : SL(2, ℝ))) • x).im = y.im
    rw [hb,Subgroup.coe_mul,Subgroup.coe_zpow,mul_smul,mul_smul,hN,inv_smul_smul,
      UpperHalfPlane.vadd_im]
  exact (originKleinPole_eq_of_scaled_height A B one_pos (fun x => by rw [hZ])).1.symm

/-- The nearest original physical cusp sites at a finite point form a
finite, nonempty set of ideal poles in every actual marked cusp lift. -/
theorem actual_origin_nearest_poles_finite (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (z : ℍ) :
    let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    let T : Set ℂ := {q | ∃ a : Γ, originKleinPole (M a) = q ∧
      ∀ b : Γ, 1 / (M a • z).im ≤ 1 / (M b • z).im}
    T.Finite ∧ T.Nonempty := by
  intro M T
  let w := P⁻¹ • z
  obtain ⟨F,hF⟩ := actual_origin_height_candidates_finite_on_window Γ P p hp hForm
    w.re w.re w.im w.im w.im_pos
  obtain ⟨a,ha⟩ := actual_origin_reciprocal_height_minimum_attained Γ P p hp hForm z
  refine ⟨?_,⟨_,a,rfl,ha⟩⟩
  let U := (fun b : Γ => originKleinPole (P⁻¹ * (b : SL(2, ℝ)))) '' (F : Set Γ)
  have hU : U.Finite := F.finite_toSet.image _
  apply hU.subset
  rintro q ⟨b,rfl,hb⟩
  have hAct (c : Γ) : M c • z = inFrame P ((c⁻¹ : Γ) : SL(2, ℝ)) • w := by
    simp only [M,w,inFrame,mul_smul,smul_inv_smul]
  have hBase : M 1 • z = w := by simp [M,w]
  have hAbove : w.im ≤ (inFrame P ((b⁻¹ : Γ) : SL(2, ℝ)) • w).im := by
    rw [←hAct]
    have hLe := hb (1 : Γ)
    rw [hBase] at hLe
    by_contra! h
    exact hLe.not_gt (one_div_lt_one_div_of_lt (M b • z).im_pos h)
  obtain ⟨c,hc,n,hcN,_⟩ := hF w ⟨le_rfl,le_rfl⟩ rfl b⁻¹ hAbove
  exact ⟨c,hc,actual_origin_pole_eq_of_left_cusp_period Γ P p hForm b⁻¹ c n hcN⟩

/-- At the fixed reference point the original decoration is twice
its physical upper half-plane frame height. -/
theorem originKleinDecoration_eq_twice_height_at_I (M : SL(2, ℝ)) :
    originKleinDecoration M = 2 * (M • UpperHalfPlane.I).im := by
  have h0 : klein UpperHalfPlane.I = 0 := by
    apply Complex.ext <;> norm_num [klein,kleinDenom,UpperHalfPlane.I_re,UpperHalfPlane.I_im]
  have hD : kleinDenom UpperHalfPlane.I / UpperHalfPlane.I.im = 2 := by
    norm_num [kleinDenom,UpperHalfPlane.I_re,UpperHalfPlane.I_im]
  have h := origin_horocycle_inverse_height_klein M UpperHalfPlane.I
  rw [h0,hD,zero_mul,Complex.zero_re,sub_zero,mul_one] at h
  field_simp [(M • UpperHalfPlane.I).im_pos.ne',(originKleinDecoration_pos M).ne'] at h
  exact h.trans (mul_comm _ _)

/-- There are only finitely many original ideal poles whose physical
origin decoration reaches any fixed positive height. -/
theorem actual_origin_boundary_weight_superlevel_finite (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (ε : ℝ) (hε : 0 < ε) : {q : ℂ | ε ≤ originKleinBoundaryWeight Γ P q}.Finite := by
  let w := P⁻¹ • UpperHalfPlane.I
  obtain ⟨F,hF⟩ := actual_origin_height_candidates_finite_on_window Γ P p hp hForm
    w.re w.re w.im (ε / 2) (half_pos hε)
  let U := (fun b : Γ => originKleinPole (P⁻¹ * (b : SL(2, ℝ)))) '' (F : Set Γ)
  have hU : U.Finite := F.finite_toSet.image _
  apply hU.subset
  intro q hq
  change ε ≤ originKleinBoundaryWeight Γ P q at hq
  by_cases hSite : ∃ a : Γ, originKleinPole (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) = q
  · obtain ⟨a,rfl⟩ := hSite
    rw [originKleinBoundaryWeight_at_site Γ P p hp hForm a,
      originKleinDecoration_eq_twice_height_at_I] at hq
    have hAct : (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) • UpperHalfPlane.I =
        inFrame P ((a⁻¹ : Γ) : SL(2, ℝ)) • w := by
      simp only [w,inFrame,mul_smul,smul_inv_smul]
    rw [hAct] at hq
    have hAbove : ε / 2 ≤ (inFrame P ((a⁻¹ : Γ) : SL(2, ℝ)) • w).im := by linarith only [hq]
    obtain ⟨b,hb,n,hbn,_⟩ := hF w ⟨le_rfl,le_rfl⟩ rfl a⁻¹ hAbove
    exact ⟨b,hb,actual_origin_pole_eq_of_left_cusp_period Γ P p hForm a⁻¹ b n hbn⟩
  · rw [originKleinBoundaryWeight_off_sites Γ P q (fun a ha => hSite ⟨a,ha⟩)] at hq
    exact (hε.not_ge hq).elim

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The actual physical origin boundary weights are everywhere nonnegative. -/
theorem originKleinBoundaryWeight_nonneg (P : SL(2, ℝ)) (q : ℂ) :
    0 ≤ originKleinBoundaryWeight Γ P q := by
  unfold originKleinBoundaryWeight
  split_ifs
  · exact (originKleinDecoration_pos _).le
  · exact le_rfl

/-- The complete actual origin decoration on the ideal circle is upper
semicontinuous, including at the other unmarked cusp orbits. -/
theorem actual_origin_boundary_weight_upperSemicontinuous (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) :
    UpperSemicontinuous (originKleinBoundaryWeight Γ P) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro ε
  by_cases hε : 0 < ε
  · exact (actual_origin_boundary_weight_superlevel_finite Γ P p hp hForm ε hε).isClosed
  · have hU : originKleinBoundaryWeight Γ P ⁻¹' Ici ε = univ := by
      ext q
      simp only [mem_preimage,mem_Ici,mem_univ,iff_true]
      exact (le_of_not_gt hε).trans (originKleinBoundaryWeight_nonneg Γ P q)
    rw [hU]
    exact isClosed_univ

end WP.V5.Brownian.BC

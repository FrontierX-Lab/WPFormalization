import Papers.WP.Proof.Geometry.ActualCuspTangencyNormal
import Papers.WP.Proof.Geometry.ActualUnitCuspFirstContact

/-! A short original geodesic joins the two shrunken cusp lifts across
their actual first contact and stays out of the entire shrunken cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicModel.Axial
open HyperbolicModel.Axial.AxisClassification HyperbolicMargulis

/-- Unit-speed physical vertical line in the original upper half-plane. -/
def cuspNormalRay (x t : ℝ) : ℍ := unipotent x • axis t

theorem cuspNormalRay_isometry (x : ℝ) : Isometry (cuspNormalRay x) :=
  (isometry_smul ℍ (unipotent x)).comp isometry_axis

theorem cuspNormalRay_point (x t : ℝ) :
    cuspNormalRay x t = cuspNormalPoint x (Real.exp t) (Real.exp_pos t) := by
  rw [cuspNormalRay,unipotent_smul,UpperHalfPlane.ext_iff,UpperHalfPlane.coe_vadd]
  apply Complex.ext <;> simp [axis,cuspNormalPoint]

/-- At the exact normalized tangency the matrix reverses signed distance
on the common normal and takes one cusp frame to the other. -/
theorem cusp_tangency_normal_reflects_distance
    (A : SL(2, ℝ)) (hc : A 1 0 ≠ 0) (v : ℝ) :
    let Y := 1 / |A 1 0|
    A • cuspNormalRay (-(A 1 1 / A 1 0)) (Real.log Y+v) =
      cuspNormalRay (A 0 0 / A 1 0) (Real.log Y-v) := by
  intro Y
  have hY : 0 < Y := one_div_pos.mpr (abs_pos.mpr hc)
  rw [cuspNormalRay_point,cusp_nonupper_matrix_vertical_normal A hc,cuspNormalRay_point]
  have hDen : (A 1 0)^2*Y = |A 1 0| := by
    dsimp only [Y]
    rw [← sq_abs (A 1 0)]
    field_simp [abs_ne_zero.mpr hc]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · rfl
  · change 1 / ((A 1 0)^2*Real.exp (Real.log Y+v)) = Real.exp (Real.log Y-v)
    rw [Real.exp_add,Real.exp_sub,Real.exp_log hY,← mul_assoc,hDen]
    dsimp only [Y]
    ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1100000 in
-- The window uses both original lifted charts and exact geodesic parameters.
/-- The original projected first-contact normal has a short embedded
interval joining distinct points on one narrower width-one cusp boundary.
Its open interval avoids that entire narrower closed cusp. -/
theorem exists_actual_shrunk_cusp_contact_normal
    (P : Γ) (hP : P ∈ primitiveParabolics Γ)
    (hUnit : (P : SL(2, ℝ)) = unipotent 1 ∨ (P : SL(2, ℝ)) = -unipotent 1)
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ (M : Γ) (h r : ℝ) (a : ℝ → ℍ), 0 < h ∧ 0 < r ∧ 2*r ≤ 1 ∧
      1 / h ≤ (OrbitSurface.area Γ univ).toReal ∧ (M : SL(2, ℝ)) 1 0 ≠ 0 ∧ Isometry a ∧
      InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 (2*r)) ∧
      ((M : SL(2, ℝ))⁻¹ • a 0).im = h ∧ (a (2*r)).im = h ∧
      (∀ z w : ℍ, h ≤ z.im → h ≤ w.im →
        (OrbitSurface.projection Γ z = OrbitSurface.projection Γ w ↔
          ∃ n : ℤ, w = (n : ℝ) +ᵥ z)) ∧
      ∀ t ∈ Ioo 0 (2*r), OrbitSurface.projection Γ (a t) ∉
        OrbitSurface.projection Γ '' {z : ℍ | h ≤ z.im} := by
  obtain ⟨M,Y,hY,hc,hYeq,hOpen,_,_,hWidth⟩ :=
    actual_signed_unit_cusp_maximal_open_band Γ P hP hUnit hFinite
  let A : SL(2, ℝ) := M
  let x := A 0 0 / A 1 0
  let x' := -(A 1 1 / A 1 0)
  let B := cuspNormalRay x
  let B' := cuspNormalRay x'
  let s := Real.log Y
  have hRef (t : ℝ) : A • B' (s+t) = B (s-t) := by
    simpa only [B,B',x,x',s,hYeq] using cusp_tangency_normal_reflects_distance A hc t
  have hBi (t : ℝ) : (B t).im = Real.exp t := by
    change (cuspNormalRay x t).im = _
    rw [cuspNormalRay_point]
    rfl
  have hB'i (t : ℝ) : (B' t).im = Real.exp t := by
    change (cuspNormalRay x' t).im = _
    rw [cuspNormalRay_point]
    rfl
  let z := B s
  obtain ⟨U,hU,hDisj⟩ := (Loops.projection_isQuotientCoveringMap Γ).disjoint z
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hU
  let r := min (ε/2) (1/4)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hrε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr₁ : 2*r ≤ 1 := by
    have hh : r ≤ 1/4 := min_le_right _ _
    linarith
  let a (t : ℝ) := B (s-r+t)
  let h := Real.exp (s+r)
  have hG : Isometry a := (cuspNormalRay_isometry x).comp (isometry_add_left (s-r))
  have hh : Y < h := by
    rw [← Real.exp_log hY]
    exact Real.exp_lt_exp.mpr (by dsimp only [s,h] at *; linarith)
  have hYw : 1 / h ≤ (OrbitSurface.area Γ univ).toReal := by
    exact (one_div_le_one_div_of_le hY hh.le).trans hWidth
  have hInsideU (t : ℝ) (ht : t ∈ Icc 0 (2*r)) : a t ∈ U := by
    apply hBall
    rw [mem_ball,show dist (a t) z = |t-r| by
      change dist (B (s-r+t)) (B s) = _
      rw [(cuspNormalRay_isometry x).dist_eq,Real.dist_eq,show s-r+t-s=t-r by ring]]
    exact (abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2])).trans_lt hrε
  have hInj : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 (2*r)) := by
    intro t ht u hu he
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ (a t) (a u)).mp he
    have hg₁ := hDisj g ⟨a u,⟨a t,hInsideU t ht,hg⟩,hInsideU u hu⟩
    exact hG.injective (by simpa only [hg₁,one_smul] using hg)
  have hAt0 : A⁻¹ • a 0 = B' (s+r) := by
    rw [show a 0 = B (s-r) from by simp [a],← hRef r,inv_smul_smul]
  have hAtR : a (2*r) = B (s+r) := by
    change B (s-r+2*r) = _
    congr 1
    ring
  have hP' : inFrame (1 : SL(2, ℝ)) P = unipotent 1 ∨
      inFrame (1 : SL(2, ℝ)) P = -unipotent 1 := by simpa [inFrame] using hUnit
  refine ⟨M,h,r,a,Real.exp_pos _,hr,hr₁,hYw,hc,hG,hInj,?_,?_,?_,?_⟩
  · rw [hAt0,hB'i]
  · rw [hAtR,hBi]
  · intro p q hp hq
    constructor
    · intro hEq
      obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Γ p q).mp hEq
      change (d : SL(2, ℝ)) • p = q at hd
      have hd₀ : (d : SL(2, ℝ)) 1 0 = 0 := by
        by_contra hn
        have ht := hOpen d hn p (hh.trans_le hp)
        rw [hd] at ht
        exact ht.not_ge (hh.le.trans hq)
      obtain ⟨n,hn⟩ := upper_in_frame_is_power Γ 1 P d hP hP'
        (by simpa [inFrame] using hd₀)
      have hs := framed_parabolic_zpow (1 : SL(2, ℝ)) P 1 hP' n p
      rw [hn,Subgroup.coe_zpow] at hd
      simp only [one_smul,mul_one] at hs
      exact ⟨n,hd.symm.trans hs⟩
    · rintro ⟨n,hn⟩
      apply (OrbitSurface.projection_eq_iff Γ p q).mpr
      have hs := framed_parabolic_zpow (1 : SL(2, ℝ)) P 1 hP' n p
      simp only [one_smul,mul_one] at hs
      exact ⟨P^n,hs.trans hn.symm⟩
  intro t ht
  have hGap (w : ℍ) (hl : Y ≤ w.im) (hu : w.im < h) :
      OrbitSurface.projection Γ w ∉ OrbitSurface.projection Γ '' {z : ℍ | h ≤ z.im} := by
    rintro ⟨q,hq,hEq⟩
    obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hEq
    change (d : SL(2, ℝ)) • q = w at hd
    by_cases hd₀ : (d : SL(2, ℝ)) 1 0 = 0
    · obtain ⟨n,hn⟩ := upper_in_frame_is_power Γ 1 P d hP hP'
        (by simpa [inFrame] using hd₀)
      have hs := framed_parabolic_zpow (1 : SL(2, ℝ)) P 1 hP' n q
      rw [hn,Subgroup.coe_zpow] at hd
      simp only [one_smul,mul_one] at hs
      have hq' : h ≤ q.im := hq
      exact hu.not_ge (by simpa only [← hd,hs,UpperHalfPlane.vadd_im] using hq')
    · have hp := hOpen d hd₀ q (hh.trans_le hq)
      rw [hd] at hp
      exact hp.not_ge hl
  by_cases ht' : t ≤ r
  · have ha : a t = A • B' (s+(r-t)) := by
      rw [hRef]
      change B (s-r+t) = _
      congr 1
      ring
    have hp : OrbitSurface.projection Γ (a t) = OrbitSurface.projection Γ (B' (s+(r-t))) :=
      ha ▸ OrbitSurface.projection_smul Γ M _
    rw [hp]
    apply hGap
    · rw [hB'i,← Real.exp_log hY]
      exact Real.exp_le_exp.mpr (by dsimp only [s]; linarith)
    · rw [hB'i]
      exact Real.exp_lt_exp.mpr (by linarith only [ht.1])
  · apply hGap
    · change Y ≤ (B (s-r+t)).im
      rw [hBi,← Real.exp_log hY]
      exact Real.exp_le_exp.mpr (by dsimp only [s]; linarith only [le_of_lt (lt_of_not_ge ht')])
    · change (B (s-r+t)).im < h
      rw [hBi]
      exact Real.exp_lt_exp.mpr (by linarith only [ht.2])

end WP.Geometry.HyperbolicCusps

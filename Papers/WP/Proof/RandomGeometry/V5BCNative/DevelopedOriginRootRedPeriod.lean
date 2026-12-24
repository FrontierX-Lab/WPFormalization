import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedArc
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcArea

/-! The root red window in the original one-period development. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise Topology ENNReal

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OpeningHead FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

/-- The original physical red graph has the actual unit cusp period. -/
theorem originRedHeight_int_periodic (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2,ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (x : ℝ) (n : ℤ) : originRedHeight Γ P (x+(n:ℝ)) = originRedHeight Γ P x := by
  have hAct (z : ℍ) (k : ℤ) :
      inFrame P ((p^k : Γ) : SL(2,ℝ)) • z = (k:ℝ) +ᵥ z := by
    have h := framed_parabolic_zpow P p 1 hForm k z
    rw [mul_one] at h
    change (P⁻¹ * ((p^k : Γ) : SL(2,ℝ)) * P) • z = _
    rw [mul_smul,mul_smul,Subgroup.coe_zpow,h,inv_smul_smul]
  have hLift (z : ℍ) (k : ℤ) (hz : z ∈ originHeightCell Γ P) :
      (k:ℝ) +ᵥ z ∈ originHeightCell Γ P := by
    intro a
    have he : inFrame P (a : SL(2,ℝ)) * inFrame P ((p^k : Γ) : SL(2,ℝ)) =
        inFrame P ((a*p^k : Γ) : SL(2,ℝ)) := by
      simp only [inFrame,Subgroup.coe_mul]
      group
    rw [UpperHalfPlane.vadd_im,←hAct,←mul_smul,he]
    exact hz (a*p^k)
  have hCompare (y : ℝ) (hy : 0 < y) :
      originRedHeight Γ P (x+(n:ℝ)) ≤ y ↔ originRedHeight Γ P x ≤ y := by
    let z : ℍ := ⟨⟨x,y⟩,hy⟩
    let w : ℍ := (n:ℝ) +ᵥ z
    have hW : w ∈ originHeightCell Γ P ↔ z ∈ originHeightCell Γ P := by
      refine ⟨fun hw => ?_,fun hz => hLift z n hz⟩
      have hEq : ((-n:ℤ):ℝ) +ᵥ w = z := by simp [w,vadd_vadd]
      exact hEq ▸ hLift w (-n) hw
    rw [originHeightCell_mem_iff_redHeight Γ P p hp hForm w,
      originHeightCell_mem_iff_redHeight Γ P p hp hForm z] at hW
    simpa [w,z,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im,add_comm] using hW
  by_contra hNe
  let a := originRedHeight Γ P (x+(n:ℝ))
  let b := originRedHeight Γ P x
  have ha : 0 ≤ a := originRedHeight_nonnegative Γ P p hp hForm _
  have hb : 0 ≤ b := originRedHeight_nonnegative Γ P p hp hForm _
  have hDiff : a ≠ b := hNe
  have hy : 0 < (a+b)/2 := by rcases lt_or_gt_of_ne hDiff with h|h <;> linarith
  have h := hCompare ((a+b)/2) hy
  change a ≤ (a+b)/2 ↔ b ≤ (a+b)/2 at h
  rcases lt_or_gt_of_ne hDiff with hlt|hgt
  · have hb' := h.mp (by linarith only [hlt])
    linarith only [hb',hlt]
  · have ha' := h.mpr (by linarith only [hgt])
    linarith only [ha',hgt]

/-- The root arc lies on the precise physical red circle in the old
width-one origin frame. -/
theorem finiteOrigin_root_red_arc_circle (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (q : ℍ) (hq : (finiteOriginUnitFrame t R • q).re = 1/2) :
    let D := (finiteOriginPeriod t R)⁻¹
    (q.re + D)^2 + q.im^2 = D^2 := by
  intro D
  let P := finiteOriginUnitFrame t R
  let z := P • q
  have hz : z.re = 1/2 := hq
  have he : P⁻¹ • z = q := inv_smul_smul _ _
  obtain ⟨hr,hi⟩ := finiteOrigin_old_root_frame_coordinates t R z
  change (P⁻¹ • z).re = -z.re * D / (z.re^2+z.im^2) at hr
  change (P⁻¹ • z).im = D * z.im / (z.re^2+z.im^2) at hi
  rw [he,hz] at hr hi
  rw [hr,hi]
  have hDen : (1/2:ℝ)^2 + z.im^2 ≠ 0 := by positivity
  field_simp [hDen]
  ring

private theorem finiteOriginRootRedArcStart_neg (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) : finiteOriginRootRedArcStart F t < 0 := by
  let R := F.realize t
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  have hP : 0 < finiteOriginPeriod t R := inv_pos.mpr
    (div_pos (by positivity)
      (WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t))
  unfold finiteOriginRootRedArcStart
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hP))
    (by norm_num)) (by positivity)

/-- The actual root red branch reaches the ideal root cusp at zero
height in its own original width-one frame. -/
theorem finiteOrigin_redHeight_at_root_cusp_eq_zero (hBC : ClassicalBCOldRootDelaunay)
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) :
    let R := F.realize t
    originRedHeight R.cusps.lift.group (finiteOriginUnitFrame t R) 0 = 0 := by
  intro R
  let Γ := R.cusps.lift.group
  let := R.cusps.discrete
  let := R.cusps.free
  let P := finiteOriginUnitFrame t R
  let b := originRedHeight Γ P
  let D := (finiteOriginPeriod t R)⁻¹
  let x₀ := finiteOriginRootRedArcStart F t
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have hWindow := finiteOrigin_actual_root_red_arc_borel_abscissas hBC F t hN
  have hWin : UpperHalfPlane.re '' {q : ℍ | q ∈ frontier (originHeightCell Γ P) ∧
       (P • q).re = 1/2} = Ico x₀ 0 := hWindow
  have hx₀ : x₀ < 0 := finiteOriginRootRedArcStart_neg F t
  let x (n : ℕ) := x₀ / (n+1:ℕ)
  have hx (n) : x n ∈ Ico x₀ 0 := by
    change x₀ ≤ x₀ / ((n+1:ℕ):ℝ) ∧ x₀ / ((n+1:ℕ):ℝ) < 0
    have hOne : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    have hPos : (0:ℝ) < ((n+1:ℕ):ℝ) := zero_lt_one.trans_le hOne
    have hLe : x₀ * ((n+1:ℕ):ℝ) ≤ x₀ := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hOne hx₀.le
    exact ⟨(le_div_iff₀ hPos).mpr hLe,div_neg_of_neg_of_pos hx₀ hPos⟩
  have hxL : Tendsto x atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat x₀).comp (tendsto_add_atTop_nat 1)
  have hEq (n) : b (x n) = Real.sqrt (D^2 - (x n+D)^2) := by
    obtain ⟨q,hq,hRe⟩ := hWin.symm ▸ hx n
    have hRed : q.im = b q.re := by
      have hf := hq.1
      rw [frontier_originHeightCell_eq_red_graph Γ P p hp hForm] at hf
      exact hf
    have hCircle : (q.re+D)^2+q.im^2 = D^2 :=
      finiteOrigin_root_red_arc_circle t R q hq.2
    rw [←hRe,←hRed,show D^2-(q.re+D)^2 = q.im^2 by linarith only [hCircle],
      Real.sqrt_sq q.im_pos.le]
  have hY : Tendsto (fun n => b (x n)) atTop (𝓝 0) := by
    have hS : Tendsto (fun n => Real.sqrt (D^2-(x n+D)^2)) atTop
        (𝓝 (Real.sqrt (D^2-(0+D)^2))) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub ((hxL.add_const D).pow 2))
    rw [zero_add,sub_self,Real.sqrt_zero] at hS
    exact hS.congr (fun n => (hEq n).symm)
  change b 0 = 0
  apply le_antisymm _ (originRedHeight_nonnegative Γ P p hp hForm 0)
  apply csSup_le (range_nonempty (fun a : Γ => originCircleHeight (inFrame P (a : SL(2,ℝ))) 0))
  rintro _ ⟨a,rfl⟩
  have ha : Continuous (originCircleHeight (inFrame P (a : SL(2,ℝ)))) := by
    unfold originCircleHeight
    fun_prop
  exact le_of_tendsto_of_tendsto ((ha.tendsto 0).comp hxL) hY
    (Eventually.of_forall (fun n => originCircleHeight_le_originRedHeight Γ P p hp hForm a (x n)))

/-- The physical root arc occupies a single terminal interval inside the
same original half-open period used by the full-area area kernel. -/
theorem finiteOrigin_actual_root_red_arc_in_period (hBC : ClassicalBCOldRootDelaunay)
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    let s := finiteOriginRootRedArcStart F t
    (-1:ℝ) < s ∧ s < 0 ∧
      EqOn (originRedHeight R.cusps.lift.group P)
        (redArcBottom (1-(finiteOriginPeriod t R)⁻¹) (finiteOriginPeriod t R)⁻¹)
        (Ico (1+s) 1) := by
  intro R P s
  let Γ := R.cusps.lift.group
  let := R.cusps.discrete
  let := R.cusps.free
  let D := (finiteOriginPeriod t R)⁻¹
  obtain ⟨p,hp,hForm⟩ := finiteOriginUnitFrame_primitive t R
  have h0 : originRedHeight Γ P 0 = 0 := finiteOrigin_redHeight_at_root_cusp_eq_zero hBC F t hN
  have hPeriod (x : ℝ) (n : ℤ) : originRedHeight Γ P (x+(n:ℝ)) = originRedHeight Γ P x :=
    originRedHeight_int_periodic Γ P p hp hForm x n
  have hMinus : originRedHeight Γ P (-1) = 0 := by
    simpa only [Int.cast_neg,Int.cast_one,zero_add,h0] using hPeriod 0 (-1)
  have hWin : UpperHalfPlane.re '' {q : ℍ | q ∈ frontier (originHeightCell Γ P) ∧
       (P • q).re = 1/2} = Ico s 0 :=
    finiteOrigin_actual_root_red_arc_borel_abscissas hBC F t hN
  have hPos (x : ℝ) (hx : x ∈ Ico s 0) : ∃ q : ℍ, q.re = x ∧ q.im = originRedHeight Γ P x ∧
      (P • q).re = 1/2 := by
    obtain ⟨q,hq,hr⟩ := hWin.symm ▸ hx
    have hf := hq.1
    rw [frontier_originHeightCell_eq_red_graph Γ P p hp hForm] at hf
    change q.im = originRedHeight Γ P q.re at hf
    exact ⟨q,hr,by simpa only [hr] using hf,hq.2⟩
  have hLower : (-1:ℝ) < s := by
    by_contra! hs
    obtain ⟨q,_,hq,_⟩ := hPos (-1) ⟨hs,by norm_num⟩
    rw [hMinus] at hq
    exact q.im_pos.ne' hq
  have hUpper : s < 0 := finiteOriginRootRedArcStart_neg F t
  refine ⟨hLower,hUpper,?_⟩
  intro x hx
  obtain ⟨q,hRe,hIm,hBisect⟩ := hPos (x-1)
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have h1 : originRedHeight Γ P x = originRedHeight Γ P (x-1) := by
    have h := hPeriod (x-1) 1
    simpa only [Int.cast_one,sub_add_cancel] using h
  have hCircle : (q.re+D)^2+q.im^2 = D^2 := finiteOrigin_root_red_arc_circle t R q hBisect
  rw [h1,←hIm]
  change q.im = Real.sqrt (D^2-(x-(1-D))^2)
  rw [show D^2-(x-(1-D))^2 = q.im^2 by rw [hRe] at hCircle; nlinarith only [hCircle],
    Real.sqrt_sq q.im_pos.le]

/-- On the original full-area law the root red window has its physical
angular mass and the exact exponential vertical tail. -/
theorem finiteOrigin_actual_root_red_window_probability (hBC : ClassicalBCOldRootDelaunay)
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    let D := (finiteOriginPeriod t R)⁻¹
    let s := finiteOriginRootRedArcStart F t
    let Λ := finiteCofiniteGroup F t
    ∀ d ≥ 0, fullAreaUpstairsKernel Λ {z | P⁻¹ • finiteOriginLift F (t,z) ∈
      developedAbove (originRedHeight R.cusps.lift.group P) (Ioo (1+s) 1) d} =
        (area Λ.val univ)⁻¹ * (ENNReal.ofReal (Real.exp (-d)) *
          ENNReal.ofReal (Real.arccos ((s+D)/D))) := by
  intro R P D s Λ d hd
  let Γ := R.cusps.lift.group
  let := R.cusps.discrete
  let := R.cusps.free
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  have hD : 0 < D := by
    change 0 < ((Real.sqrt 2 / finiteOriginScale t.val)⁻¹)⁻¹
    rw [inv_inv]
    exact div_pos (by positivity)
      (WP.V5.Brownian.BC.OriginLevelDictionary.actual_finiteOriginScale_positive t)
  obtain ⟨hLow,hHigh,hArc⟩ := finiteOrigin_actual_root_red_arc_in_period hBC F t hN
  let c := 1-D
  let β := Real.arccos ((s+D)/D)
  have hW : UpperHalfPlane.re '' {q : ℍ | q ∈ frontier (originHeightCell Γ P) ∧
       (P • q).re = 1/2} = Ico s 0 :=
    finiteOrigin_actual_root_red_arc_borel_abscissas hBC F t hN
  obtain ⟨q,hq,hRe⟩ := hW.symm ▸ (show s ∈ Ico s 0 from ⟨le_rfl,hHigh⟩)
  have hCircle : (q.re+D)^2+q.im^2 = D^2 := finiteOrigin_root_red_arc_circle t R q hq.2
  rw [hRe] at hCircle
  have hSq : (s+D)^2 < D^2 := by nlinarith only [hCircle,sq_pos_of_pos q.im_pos]
  have hAbs : |s+D| < D := by
    apply (sq_lt_sq₀ (abs_nonneg _) hD.le).mp
    rwa [sq_abs]
  obtain ⟨hLower,hUpper⟩ := abs_lt.mp hAbs
  have hCos : Real.cos β = (s+D)/D := Real.cos_arccos
    ((le_div_iff₀ hD).mpr (by linarith only [hLower]))
    ((div_le_iff₀ hD).mpr (by linarith only [hUpper]))
  have hWin : redArcAbscissas c D 0 β = Ioo (1+s) 1 := by
    unfold redArcAbscissas
    rw [hCos,Real.cos_zero,mul_one,mul_div_cancel₀ _ hD.ne']
    congr 1 <;> dsimp [c] <;> ring
  have hEq : developedAbove (originRedHeight Γ P) (Ioo (1+s) 1) d =
      developedAbove (redArcBottom c D) (redArcAbscissas c D 0 β) d := by
    rw [hWin]
    ext z
    change (z.re ∈ Ioo (1+s) 1 ∧ originRedHeight Γ P z.re * Real.exp d < z.im) ↔
      (z.re ∈ Ioo (1+s) 1 ∧ redArcBottom c D z.re * Real.exp d < z.im)
    exact and_congr_right (fun hz => by rw [hArc ⟨hz.1.le,hz.2⟩])
  have hIn : Ioo (1+s) 1 ⊆ Ico (0:ℝ) 1 := fun x hx =>
    ⟨(show 0 ≤ 1+s by linarith only [hLow]).trans hx.1.le,hx.2⟩
  rw [finiteOrigin_actual_fullArea_developed_window_probability F t (Ioo (1+s) 1)
      measurableSet_Ioo hIn d hd]
  change (area Λ.val univ)⁻¹ * volume (developedAbove (originRedHeight Γ P) (Ioo (1+s) 1) d) = _
  rw [hEq,volume_developed_redArc c D 0 β d hD le_rfl (Real.arccos_nonneg _)
    (Real.arccos_le_pi _),sub_zero]

end WP.V5.Brownian.BC

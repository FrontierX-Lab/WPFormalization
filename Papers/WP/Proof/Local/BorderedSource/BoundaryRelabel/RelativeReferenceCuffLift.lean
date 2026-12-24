import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkedCurveWord
import Papers.WP.Proof.Topology.Annulus.CircleHomeomorphIsotopy

/-! A matching actual circle traversal identifies the full lifted
wall and the same deck conjugator on its primitive word. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Function Metric
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Topology.PlanarJordanBridge (circleParam)
open WP.Topology.SimpleLoopPrimitive (circle_homeomorph_global_real_lift)

private theorem real_lift_integer_shift (U : C(ℝ,ℝ)) (s : ℤ)
    (hShift : ∀ x, U (x+1) = U x+s) (n : ℤ) (x : ℝ) :
    U (x+n) = U x + (n : ℝ) * s := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [show x + ((n : ℝ) + 1) = (x + n) + 1 by ring,hShift,ih]
    ring
  | pred n ih =>
    push_cast at ih ⊢
    have h := hShift (x + (-(n : ℝ) - 1))
    rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring,ih] at h
    linarith

private theorem signed_real_circle_lift_surjective
    (U : C(ℝ,ℝ)) (h : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ))
    (hCover : ∀ x, (U x : AddCircle (1:ℝ)) = h (x : AddCircle (1:ℝ)))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hShift : ∀ x, U (x+1) = U x+s) :
    Surjective U := by
  intro y
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (h.symm (y : AddCircle (1:ℝ)))
  have hU : (U x : AddCircle (1:ℝ)) = (y : AddCircle (1:ℝ)) := by
    rw [hCover]
    change h ((x : ℝ) : AddCircle (1:ℝ)) = _
    rw [show ((x : ℝ) : AddCircle (1:ℝ)) = _ from hx,h.apply_symm_apply]
  have hDiff : ((y-U x : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub,hU,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hDiff
  refine ⟨x + ((k*s : ℤ) : ℝ),?_⟩
  rw [real_lift_integer_shift U s hShift,Int.cast_mul]
  have hK : (k : ℝ) = y-U x := by simpa only [zsmul_eq_mul,mul_one] using hk
  rcases hs with h | h <;> norm_num [h] <;> linarith

/-- The whole actual lifted line is transported to a single original
lift of the replacement cuff. Its literal deck translation matches
the same conjugator, with the circle's signed degree. -/
theorem original_reference_cuff_wall_transport
    (R : SurfaceGroup) (l : SL2Lift (Deck R))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a b : PSLAxis R) (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R))
    (hE : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (e d : PSL2) • F z)
    (C : sphere (0:ℂ) 1 ≃ₜ sphere (0:ℂ) 1)
    (hMatch : ∀ (t : unitInterval) (u : ℝ), C (circleParam (t:ℝ)) = circleParam u →
      projection R (F (a.axis ((t:ℝ)*a.period))) = projection R (b.axis (u*b.period))) :
    ∃ (d : Deck R) (s : ℤ), (s = 1 ∨ s = -1) ∧ e a.deck = d * b.deck^s * d⁻¹ ∧
      F '' range a.axis = (fun z : ℍ => (d : PSL2) • z) '' range b.axis := by
  let J := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  let J₀ : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ) := J.trans (C.trans J.symm)
  obtain ⟨U,_,hU,s,hs,hShift⟩ := circle_homeomorph_global_real_lift J₀
  have hSur := signed_real_circle_lift_surjective U J₀ hU s hs hShift
  have hParam (t : ℝ) : C (circleParam t) = circleParam (U t) := by
    have h := congrArg J (hU t)
    change J ((U t : ℝ) : AddCircle (1:ℝ)) = J (J.symm (C (J (t : AddCircle (1:ℝ))))) at h
    rw [J.apply_symm_apply] at h
    simpa only [J,circleParam,AddCircle.homeomorphCircle_apply] using h.symm
  have hCirclePeriod : Periodic circleParam 1 := by
    intro t
    change AddCircle.toCircle ((t+1 : ℝ) : AddCircle (1:ℝ)) = AddCircle.toCircle (t : AddCircle (1:ℝ))
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]
  have hAxisPeriod : Periodic (fun t : ℝ => projection R (F (a.axis (t*a.period)))) 1 := by
    intro t
    change projection R (F (a.axis ((t+1)*a.period))) = projection R (F (a.axis (t*a.period)))
    rw [add_mul,one_mul,← a.translates,hE]
    exact projection_smul R (e a.deck) _
  have hAll (t : ℝ) : projection R (F (a.axis (t*a.period))) = projection R (b.axis ((U t)*b.period)) := by
    let v : unitInterval :=
      ⟨toIcoMod one_pos 0 t,(toIcoMod_mem_Ico' one_pos t).1,(toIcoMod_mem_Ico' one_pos t).2.le⟩
    have hV : circleParam v.val = circleParam t := hCirclePeriod.sub_zsmul_eq (toIcoDiv one_pos 0 t)
    have hProj : projection R (F (a.axis (v.val*a.period))) = projection R (F (a.axis (t*a.period))) :=
      hAxisPeriod.sub_zsmul_eq (toIcoDiv one_pos 0 t)
    exact hProj.symm.trans (hMatch v (U t) ((congrArg C hV).trans (hParam t)))
  obtain ⟨d,hd⟩ := (projection_eq_iff R _ _).mp (hAll 0).symm
  let A (t : ℝ) := F (a.axis (t*a.period))
  let B (t : ℝ) := (d : PSL2) • b.axis ((U t)*b.period)
  have hA : Continuous A := F.continuous.comp (a.isometry.continuous.comp (continuous_id.mul continuous_const))
  have hB : Continuous B := (isometry_smul ℍ (d : PSL2)).continuous.comp
    (b.isometry.continuous.comp (U.continuous.mul continuous_const))
  have hProj : WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ A =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ B := by
    funext t
    apply (liftHomeomorph R l).injective
    change projection R (A t) = projection R (B t)
    exact (hAll t).trans (projection_smul R d _).symm
  have hEq : A = B :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap l.group).eq_of_comp_eq
      hA hB hProj 0 hd.symm
  have hAxis (t : ℝ) : F (a.axis (t*a.period)) = (d : PSL2) • b.axis ((U t)*b.period) :=
    congrFun hEq t
  have hRange : F '' range a.axis = (fun z : ℍ => (d : PSL2) • z) '' range b.axis := by
    ext z
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      refine ⟨_,mem_range_self ((U (t/a.period))*b.period),?_⟩
      have h := hAxis (t/a.period)
      rw [div_mul_cancel₀ _ a.period_pos.ne'] at h
      exact h.symm
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      obtain ⟨y,hy⟩ := hSur (t/b.period)
      refine ⟨_,mem_range_self (y*a.period),?_⟩
      have h := hAxis y
      rwa [hy,div_mul_cancel₀ _ b.period_pos.ne'] at h
  have hEnd : b.axis (U 1*b.period) = ((b.deck^s : Deck R) : PSL2) • b.axis (U 0*b.period) := by
    have h := hShift 0
    rw [zero_add] at h
    rcases hs with he | he
    · rw [he] at h ⊢
      rw [h,Int.cast_one,add_mul,one_mul,← b.translates,zpow_one]
    · rw [he] at h ⊢
      rw [h,Int.cast_neg,Int.cast_one,add_mul,neg_one_mul,zpow_neg_one,Subgroup.coe_inv]
      have he' := b.translates (U 0*b.period-b.period)
      rw [sub_add_cancel] at he'
      rw [← sub_eq_add_neg,← he',inv_smul_smul]
  let _ : IsCancelSMul (Deck R) ℍ :=
    WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree R.val.group R.property.2
  have ha₁ : a.axis ((1 : ℝ)*a.period) = (a.deck : PSL2) • a.axis ((0 : ℝ)*a.period) := by
    rw [one_mul,zero_mul,a.translates,zero_add]
  have hConj : e a.deck * d = d * b.deck^s := by
    apply IsCancelSMul.right_cancel _ _ (b.axis (U 0*b.period))
    change ((e a.deck : PSL2)*(d : PSL2)) • b.axis (U 0*b.period) =
      ((d : PSL2)*((b.deck^s : Deck R) : PSL2)) • b.axis (U 0*b.period)
    rw [mul_smul,mul_smul,← hAxis 0,← hE,← ha₁,hAxis 1,hEnd]
  exact ⟨d,s,hs,by rw [← hConj,mul_inv_cancel_right],hRange⟩

#print axioms original_reference_cuff_wall_transport

end WP.V5.Local.BorderedSource

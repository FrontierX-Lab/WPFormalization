import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuffLiftedPhase
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CoincidentAxisParameters

/-! For a based geometric comparison, matching the actual primitive
generator makes the lifted affine cuff land in the named target axis. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel Axial
open WP.V5.BoundaryRelabelProposal

private theorem range_of_signed_translation
    (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
    (u : ℝ → ℍ) (hu : Isometry u) (T : ℝ) (hT : T ≠ 0)
    (hAct : ∀ t, g • u t = u (t + T)) :
    range u = range (Classification.hyperbolicAxis g hg) := by
  by_cases hPos : 0 < T
  · exact Uniqueness.range_axis_eq g hg u hu T hPos hAct
  · let w (t : ℝ) := u (-t)
    have hw : Isometry w := hu.comp isometry_neg
    have hTw : ∀ t, g • w t = w (t + -T) := by
      intro t
      change g • u (-t) = u (-(t + -T))
      rw [hAct]
      congr 1
      ring
    have hRange : range w = range u := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨-t,rfl⟩
      · rintro ⟨t,rfl⟩
        exact ⟨-t,by simp [w]⟩
    rw [← hRange]
    have hNeg : 0 < -T := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hPos) hT)
    exact Uniqueness.range_axis_eq g hg w hw (-T) hNeg hTw

/-- A true angular comparison of two named complete cuff lifts becomes
an affine map in their own positive length parameters. The exact same
nonzero signed primitive on both sides determines the slope. -/
theorem exists_original_named_moving_cuff_phase
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (u v : ℝ → ℍ) (hu : Isometry u) (hv : Isometry v)
    (G : ℍ ≃ₜ ℍ) (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (Ls Lt : ℝ) (hs : 0 < Ls) (ht : 0 < Lt)
    (q a b : ℝ) (hq : q ≠ 0) (ha : a ≠ 0)
    (hAngular : ∀ t, OrbitSurface.projection D (G (u t)) =
      OrbitSurface.projection D (v (a * t + b)))
    (hMark : ∀ t, G (u (t + q * Ls)) = A • G (u t))
    (hTarget : ∀ t, A • v t = v (t + q * Lt)) :
    ∃ p : ℝ, ∀ t, G (u t) = v ((Lt / Ls) * t + p) := by
  obtain ⟨δ,hδ⟩ := original_real_curve_lift_from_pointwise_projection D
    (fun t => G (u t)) (fun t => v (a * t + b)) (G.continuous.comp hu.continuous)
    (hv.continuous.comp ((continuous_const.mul continuous_id).add continuous_const))
    hAngular
  let w (t : ℝ) := (δ : SL(2, ℝ)) • v t
  have hw : Isometry w := (isometry_smul ℍ (δ : SL(2, ℝ))).comp hv
  have hLift (t : ℝ) : G (u t) = w (a * t + b) := hδ t
  have hwStep (r : ℝ) : A • w r = w (r + a * (q * Ls)) := by
    let t := (r - b) / a
    have he : a * t + b = r := by
      dsimp [t]
      field_simp
      ring
    rw [← he,← hLift,← hMark,hLift]
    congr 1
    ring
  have hRange : range w = range v :=
    (range_of_signed_translation A hA w hw (a * (q * Ls))
      (mul_ne_zero ha (mul_ne_zero hq hs.ne')) hwStep).trans
    (range_of_signed_translation A hA v hv (q * Lt) (mul_ne_zero hq ht.ne') hTarget).symm
  obtain ⟨c,e,_,he⟩ := coincident_axes_signed_parameters w v hw hv hRange
  have hFull (t : ℝ) : G (u t) = v (c + e * (a * t + b)) := (hLift t).trans (he _)
  have hEq := hv.injective ((hFull (0 + q * Ls)).symm.trans
    ((hMark 0).trans (by rw [hFull,hTarget])))
  have hCoeff : e * a * Ls = Lt := by
    apply mul_left_cancel₀ hq
    linarith only [show q * (e * a * Ls) = e * (a * (q * Ls)) by ring, hEq]
  have hSlope : e * a = Lt / Ls := (eq_div_iff hs.ne').mpr hCoeff
  refine ⟨c + e * b,fun t => (hFull t).trans ?_⟩
  apply congrArg v
  rw [← hSlope]
  ring

end WP.V5.Local.MarkedReference

import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallLocalLifting
import Papers.WP.Proof.Geometry.FiniteTriangleSLNormalization

/-! The pointed ambient-ball metric recovers each actual deck action whose
root displacement is strictly less than twice the ball radius. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

private theorem exists_hyperbolic_midpoint (x y : ℍ) :
    ∃ z : ℍ, dist z x = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  obtain ⟨P, hx, hy⟩ := canonical_exists_pair_vertical x y
  let a := Real.log (P • x).im
  let b := Real.log (P • y).im
  let t := (a + b) / 2
  let q : ℍ := ⟨⟨0, Real.exp t⟩, Real.exp_pos _⟩
  let z : ℍ := P⁻¹ • q
  have hP : P • z = q := smul_inv_smul P q
  have hi := isometry_smul ℍ P
  have hXY : dist x y = |a - b| := by
    rw [← hi.dist_eq, UpperHalfPlane.dist_of_re_eq (hx.trans hy.symm), Real.dist_eq]
  have hZX : dist z x = |t - a| := by
    rw [← hi.dist_eq, hP, UpperHalfPlane.dist_of_re_eq (show q.re = (P • x).re from hx.symm),
      Real.dist_eq]
    change |Real.log (Real.exp t) - a| = _
    rw [Real.log_exp]
  have hZY : dist z y = |t - b| := by
    rw [← hi.dist_eq, hP, UpperHalfPlane.dist_of_re_eq (show q.re = (P • y).re from hy.symm),
      Real.dist_eq]
    change |Real.log (Real.exp t) - b| = _
    rw [Real.log_exp]
  refine ⟨z, ?_, ?_⟩
  · rw [hZX, hXY, show t - a = (b - a) / 2 by dsimp [t]; ring, abs_div,
      abs_sub_comm b a, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [hZY, hXY, show t - b = (a - b) / 2 by dsimp [t]; ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]

variable (Γ Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- An actual short deck action is recovered globally from one true
open overlap inside the upstairs ball. -/
theorem short_deck_recognized_of_global_lift {o p : ℍ} {r : ℝ}
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r) (E : ℍ ≃ᵢ ℍ)
    (hE : ∀ z : ball o r,
      OrbitSurface.projection Δ (E z.val) = quotientBallRead Γ Δ F z)
    (a : Γ) (ha : dist (a • o) o < 2 * r) :
    ∃ b : Δ, ∀ z : ℍ, E (a • z) = b • E z := by
  let V := ball o r ∩ ((fun z : ℍ => a • z) ⁻¹' ball o r)
  have hAi := OrbitSurface.isometry_action Γ a
  have hVₒ : IsOpen V := isOpen_ball.inter (isOpen_ball.preimage hAi.continuous)
  have hDist : dist o (a⁻¹ • o) < 2 * r := by
    rwa [← hAi.dist_eq, smul_inv_smul]
  obtain ⟨z, hza, hzb⟩ := exists_hyperbolic_midpoint o (a⁻¹ • o)
  have hz₁ : z ∈ ball o r := by
    rw [mem_ball, hza]
    linarith
  have hz₂ : a • z ∈ ball o r := by
    rw [mem_ball, ← smul_inv_smul a o, hAi.dist_eq, hzb]
    linarith
  have hzV : z ∈ V := ⟨hz₁, hz₂⟩
  have hOrbit : ∀ w ∈ V, OrbitSurface.projection Δ (E w) =
      OrbitSurface.projection Δ (E (a • w)) := by
    intro w hw
    let u : ball o r := ⟨w, hw.1⟩
    let v : ball o r := ⟨a • w, hw.2⟩
    change OrbitSurface.projection Δ (E u.val) = OrbitSurface.projection Δ (E v.val)
    rw [hE u, hE v]
    have he : upstairsBallProjection Γ u = upstairsBallProjection Γ v := by
      apply Subtype.ext
      change OrbitSurface.projection Γ w = OrbitSurface.projection Γ (a • w)
      exact (OrbitSurface.projection_smul Γ a w).symm
    change (F (upstairsBallProjection Γ u)).val = (F (upstairsBallProjection Γ v)).val
    rw [he]
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Δ _ _).mp (hOrbit z hzV)
  refine ⟨b, fun w => ?_⟩
  obtain ⟨e, he, hi⟩ := OrbitSurface.exists_ball_projection_isometry Δ (E (a • z))
  let f (w : ℍ) := E (a • w)
  let g (w : ℍ) := b • E w
  have hf : Isometry f := E.isometry.comp hAi
  have hg : Isometry g := (OrbitSurface.isometry_action Δ b).comp E.isometry
  let W := V ∩ (f ⁻¹' ball (E (a • z)) e) ∩ (g ⁻¹' ball (E (a • z)) e)
  have hW : IsOpen W := (hVₒ.inter (isOpen_ball.preimage hf.continuous)).inter
    (isOpen_ball.preimage hg.continuous)
  have hzW : z ∈ W := ⟨⟨hzV, mem_ball_self he⟩, by
    change b • E z ∈ ball (E (a • z)) e
    rw [hb]
    exact mem_ball_self he⟩
  have hfg : f = g := hyperbolic_isometry_ext_of_eqOn_open f g hf hg hW ⟨z, hzW⟩ (by
    intro v hv
    have hπ : OrbitSurface.projection Δ (f v) = OrbitSurface.projection Δ (g v) :=
      (hOrbit v hv.1.1).symm.trans (OrbitSurface.projection_smul Δ b (E v)).symm
    exact congrArg Subtype.val (hi.injective hπ :
      (⟨f v, hv.1.2⟩ : ball (E (a • z)) e) = ⟨g v, hv.2⟩))
  exact congrFun hfg w

/-- The same global lift projects to the original pointed ambient-ball map
and simultaneously recovers every true short deck in both directions. -/
theorem pointed_ball_recognizes_short_decks_with_lift {o p : ℍ} {r : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le) :
    ∃ E : ℍ ≃ᵢ ℍ, E o = p ∧
      (∀ z : ball o r, OrbitSurface.projection Δ (E z.val) = quotientBallRead Γ Δ F z) ∧
      (∀ a : Γ, dist (a • o) o < 2 * r → ∃ b : Δ, ∀ z : ℍ, E (a • z) = b • E z) ∧
      (∀ b : Δ, dist (b • p) p < 2 * r → ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z) := by
  obtain ⟨E, hEp, hE⟩ := quotientBallRead_global_lift Γ Δ hr F hF
  refine ⟨E, hEp, hE, short_deck_recognized_of_global_lift Γ Δ F E hE, ?_⟩
  have hEi (w : ball p r) : OrbitSurface.projection Γ (E.symm w.val) =
      quotientBallRead Δ Γ F.symm w := by
    have hwb : E.symm w.val ∈ ball o r := by
      change dist (E.symm w.val) o < r
      rw [← E.dist_eq, E.apply_symm_apply, hEp]
      exact w.property
    have h := hE ⟨E.symm w.val, hwb⟩
    rw [E.apply_symm_apply] at h
    have hs : F.symm (upstairsBallProjection Δ w) =
        upstairsBallProjection Γ (⟨E.symm w.val, hwb⟩ : ball o r) := by
      apply F.injective
      rw [F.apply_symm_apply]
      exact Subtype.ext h
    exact (congrArg Subtype.val hs).symm
  intro b hb
  obtain ⟨a, ha⟩ := short_deck_recognized_of_global_lift Δ Γ F.symm E.symm hEi b hb
  refine ⟨a, fun z => ?_⟩
  have h := congrArg E (ha (E z))
  simpa only [E.apply_symm_apply, E.symm_apply_apply] using h.symm

/-- The same global lift simultaneously recovers every true short deck in
both directions from the original pointed ambient-ball isometry. -/
theorem pointed_ball_recognizes_short_decks {o p : ℍ} {r : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le) :
    ∃ E : ℍ ≃ᵢ ℍ, E o = p ∧
      (∀ a : Γ, dist (a • o) o < 2 * r → ∃ b : Δ, ∀ z : ℍ, E (a • z) = b • E z) ∧
      (∀ b : Δ, dist (b • p) p < 2 * r → ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z) := by
  obtain ⟨E,hE,_,hForward,hReverse⟩ := pointed_ball_recognizes_short_decks_with_lift Γ Δ hr F hF
  exact ⟨E,hE,hForward,hReverse⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap

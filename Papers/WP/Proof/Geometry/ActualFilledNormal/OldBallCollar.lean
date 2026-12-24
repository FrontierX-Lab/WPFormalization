import Papers.WP.Proof.Geometry.ActualFilledNormal.OldWindowDecks
import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalCollarReadout

/-! The genuine old unframed ball carries the actual collar multiplier on
its smaller concentric domain. The same lift realizes the given old map. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.GlobalCollarFactor
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.CollarInflation

section ActualGroup
variable (Γ Δ : Subgroup SL(2, ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

private theorem old_groupGlobalFactor_eq_of_nontrivial
    (E : ℍ ≃ᵢ ℍ) (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : Γ, dist (a • o) o < s →
      ∃ b : Δ, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : Δ, dist (b • E o) (E o) < s →
      ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z)
    (z : ℍ) (hBudget : 2 * dist z o + 1/2 ≤ s)
    (hne : groupGlobalFactor Γ (OrbitSurface.projection Γ z) ≠ 1) :
    groupGlobalFactor Γ (OrbitSurface.projection Γ z) =
      groupGlobalFactor Δ (OrbitSurface.projection Δ (E z)) := by
  obtain ⟨A,hA,hPA,hLen,hWidth,hDisp⟩ := exists_visible_primitive_of_groupGlobalFactor_ne_one Γ z hne
  have hAne : A ≠ 1 := by
    intro he
    rw [he] at hA
    norm_num [Matrix.trace_fin_two] at hA
  have hSmall : dist (A • o) o < s := by
    have h₁ := dist_triangle (A • o) (A • z) o
    have h₂ := dist_triangle (A • z) z o
    rw [(OrbitSurface.isometry_action Γ A).dist_eq,dist_comm o z] at h₁
    have hDisp' : dist (A • z) z < 1/2 := by
      change dist ((A : SL(2,ℝ)) • z) z < 1/2
      rwa [dist_comm]
    linarith
  obtain ⟨B,hAct,_,hPB,hL⟩ := old_window_primitive_deck_transport Γ Δ
    E o s hFwd hBack A hSmall hAne hPA
  have hB := (hyperbolic_trace_eq_of_isometric_action E (A : SL(2,ℝ)) (B : SL(2,ℝ)) hAct).mp hA
  have hD : dist (E z) ((B : SL(2,ℝ)) • E z) = dist z ((A : SL(2,ℝ)) • z) := by
    change dist (E z) (B • E z) = dist z (A • z)
    rw [← hAct z,E.dist_eq]
  have hLenB : translationLength (B : SL(2,ℝ)) ≤ collarDelta := hL ▸ hLen
  have hWidthB : visibleCircumference (translationLength (B : SL(2,ℝ)))
      (dist (E z) ((B : SL(2,ℝ)) • E z)) ≤ 6 * collarB := by
    rwa [← hL,hD]
  have hC := groupGlobalFactor_eq_of_visible_primitive Γ A hA hPA hLen z hWidth
  have hD' := groupGlobalFactor_eq_of_visible_primitive Δ B hB hPB hLenB (E z) hWidthB
  dsimp only at hC hD'
  rw [hC,hD',hL,hD]

/-- Actual collar multiplier equality under a physical local lift. The
conditions are exactly the two short-deck readouts of the old ball. -/
theorem old_groupGlobalFactor_eq_of_local_lift
    (E : ℍ ≃ᵢ ℍ) (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : Γ, dist (a • o) o < s →
      ∃ b : Δ, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : Δ, dist (b • E o) (E o) < s →
      ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z)
    (z : ℍ) (hBudget : 2 * dist z o + 1/2 ≤ s) :
    groupGlobalFactor Γ (OrbitSurface.projection Γ z) =
      groupGlobalFactor Δ (OrbitSurface.projection Δ (E z)) := by
  by_cases hC : groupGlobalFactor Γ (OrbitSurface.projection Γ z) = 1
  · by_cases hD : groupGlobalFactor Δ (OrbitSurface.projection Δ (E z)) = 1
    · exact hC.trans hD.symm
    · have hBudget' : 2 * dist (E z) (E o) + 1/2 ≤ s := by rwa [E.dist_eq]
      have hForward' (b : Δ) (hb : dist (b • E o) (E o) < s) :
          ∃ a : Γ, ∀ x : ℍ, E.symm (b • x) = a • E.symm x := by
        obtain ⟨a,ha⟩ := hBack b hb
        refine ⟨a,fun x => E.injective ?_⟩
        rw [E.apply_symm_apply,ha,E.apply_symm_apply]
      have hBackward' (a : Γ) (ha : dist (a • E.symm (E o)) (E.symm (E o)) < s) :
          ∃ b : Δ, ∀ x : ℍ, E.symm (b • x) = a • E.symm x := by
        rw [E.symm_apply_apply] at ha
        obtain ⟨b,hb⟩ := hFwd a ha
        refine ⟨b,fun x => E.injective ?_⟩
        rw [E.apply_symm_apply,hb,E.apply_symm_apply]
      have h := old_groupGlobalFactor_eq_of_nontrivial Δ Γ E.symm (E o) s
        hForward' hBackward' (E z) hBudget' hD
      rwa [E.symm_apply_apply,eq_comm] at h
  · exact old_groupGlobalFactor_eq_of_nontrivial Γ Δ E o s hFwd hBack z hBudget hC

end ActualGroup

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance oldBallFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance oldBallFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance oldBallSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance oldBallSecondFree : IsCancelSMul D.lift.group ℍ := D.free

theorem old_globalFactor_eq_of_local_lift
    (E : ℍ ≃ᵢ ℍ) (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : C.lift.group, dist (a • o) o < s →
      ∃ b : D.lift.group, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : D.lift.group, dist (b • E o) (E o) < s →
      ∃ a : C.lift.group, ∀ z : ℍ, E (a • z) = b • E z)
    (z : ℍ) (hBudget : 2 * dist z o + 1/2 ≤ s) :
    globalFactor C (OrbitSurface.projection C.lift.group z) =
      globalFactor D (OrbitSurface.projection D.lift.group (E z)) := by
  rw [← groupGlobalFactor_eq_globalFactor C, ← groupGlobalFactor_eq_globalFactor D]
  exact old_groupGlobalFactor_eq_of_local_lift C.lift.group D.lift.group E o s hFwd hBack z hBudget

/-- The original old rooted ambient ball itself determines the collar
multiplier on its smaller physical window, with the original, possibly
orientation-reversing, ball isometry and the original quotient projections. -/
theorem old_rooted_ball_recovers_globalFactor {o p : ℍ} {r : ℝ} (hr : 0 < r)
    (F : AmbientBall C.lift.group (OrbitSurface.projection C.lift.group o) r ≃ᵢ
      AmbientBall D.lift.group (OrbitSurface.projection D.lift.group p) r)
    (hF : F (ambientBallRoot C.lift.group (OrbitSurface.projection C.lift.group o) r hr.le) =
      ambientBallRoot D.lift.group (OrbitSurface.projection D.lift.group p) r hr.le) :
    ∃ E : ℍ ≃ᵢ ℍ, E o = p ∧
      (∀ z : ball o r, OrbitSurface.projection D.lift.group (E z.val) =
        quotientBallRead C.lift.group D.lift.group F z) ∧
      ∀ z : ℍ, 2 * dist z o + 1/2 ≤ 2*r →
        globalFactor C (OrbitSurface.projection C.lift.group z) =
          globalFactor D (OrbitSurface.projection D.lift.group (E z)) := by
  obtain ⟨E,hE,hLift,hFwd,hBack⟩ :=
    pointed_ball_recognizes_short_decks_with_lift C.lift.group D.lift.group hr F hF
  refine ⟨E,hE,hLift,old_globalFactor_eq_of_local_lift C D E o (2*r) hFwd ?_⟩
  simpa only [hE] using hBack

end WP.V5.Spectral.GlobalCollarFactor

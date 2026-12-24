import Papers.WP.Proof.Geometry.ActualFilledNormal.OldWindowCuspClasses
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldBallCollar
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.LocallyFinite

/-! Old-ball readout of the exact modified coefficients on the original
quotients, independently of their total areas and numbers of ends. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.CuspRelative
open WP.V5.Local WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.GlobalCollarFactor

variable (Γ Δ : Subgroup SL(2, ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The marked primitive seen at an old point gives the literal physical cap
factor, including the original inner boundary. -/
theorem groupCapFactor_eq_of_visible_parabolic (a : primitiveParabolics Γ)
    (z : ℍ) (hd : dist z (a.val • z) ≤ 2 * normInnerCut) :
    groupCapFactor Γ (OrbitSurface.projection Γ z) =
      heightRatio (uniformHeight (dist z (a.val • z) / 2)) := by
  let c := Quotient.mk (parabolicCuspSetoid Γ) a
  have hDeep : normInnerCut < (1/4 : ℝ) := normInnerCut_le_outer.trans_lt (by norm_num)
  have hz : z ∈ displacementRegion a.val (1/4) := by
    change dist z (a.val • z) < 2*(1/4)
    linarith
  have hx : OrbitSurface.projection Γ z ∈ cuspClassRegionAt Γ (1/4) c := ⟨z,hz,rfl⟩
  rw [groupCapFactor_at_actual_cusp Γ c _ hx]
  unfold classCapFactor
  rw [dite_eq_left hx,groupCuspHeight_of_primitive Γ c a.val a.property rfl z hz hx]
  rfl

/-- Every nontrivial actual old cap multiplier has a primitive witness at the
given lift, including the original closed inner cutoff. -/
theorem exists_visible_parabolic_of_groupCapFactor_ne_one (z : ℍ)
    (hne : groupCapFactor Γ (OrbitSurface.projection Γ z) ≠ 1) :
    ∃ a : primitiveParabolics Γ, dist z (a.val • z) ≤ 2 * normInnerCut := by
  have hExists : ∃ c : ParabolicCuspClass Γ,
      OrbitSurface.projection Γ z ∈ closure (cuspClassRegionAt Γ normInnerCut c) := by
    by_contra! h
    have hall (c : ParabolicCuspClass Γ) : classCapFactor Γ c (OrbitSurface.projection Γ z) = 1 :=
      classCapFactor_eq_one_not_inner Γ c _ (fun hc => h c (subset_closure hc))
    exact hne (by simp only [groupCapFactor,hall,sub_self,tsum_zero,add_zero])
  obtain ⟨c,hc⟩ := hExists
  obtain ⟨a,_,hd⟩ := (old_point_mem_closed_cuspClass_iff Γ c z normInnerCut normInnerCut_pos).mp hc
  exact ⟨a,hd⟩

private theorem old_groupCapFactor_eq_of_nontrivial
    (E : ℍ ≃ᵢ ℍ) (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : Γ, dist (a • o) o < s →
      ∃ b : Δ, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : Δ, dist (b • E o) (E o) < s →
      ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z)
    (z : ℍ) (hBudget : 2 * dist z o + 2*normInnerCut < s)
    (hne : groupCapFactor Γ (OrbitSurface.projection Γ z) ≠ 1) :
    groupCapFactor Γ (OrbitSurface.projection Γ z) =
      groupCapFactor Δ (OrbitSurface.projection Δ (E z)) := by
  obtain ⟨p,hp⟩ := exists_visible_parabolic_of_groupCapFactor_ne_one Γ z hne
  let c := Quotient.mk (parabolicCuspSetoid Γ) p
  have hc := (old_point_mem_closed_cuspClass_iff Γ c z normInnerCut normInnerCut_pos).mpr ⟨p,rfl,hp⟩
  obtain ⟨a,b,_,hAction,hDa,_⟩ := old_window_visible_cuspClass_transport Γ Δ E o s
    hFwd hBack z normInnerCut normInnerCut_pos hBudget c hc
  have hDb : dist (E z) (b.val • E z) ≤ 2*normInnerCut := by rwa [← hAction z,E.dist_eq]
  have hDist : dist z (a.val • z) = dist (E z) (b.val • E z) := by
    rw [← hAction z,E.dist_eq]
  rw [groupCapFactor_eq_of_visible_parabolic Γ a z hDa,
    groupCapFactor_eq_of_visible_parabolic Δ b (E z) hDb,hDist]

/-- The original old cap multiplier is preserved by the detected local lift. -/
theorem old_groupCapFactor_eq_of_local_lift
    (E : ℍ ≃ᵢ ℍ) (o : ℍ) (s : ℝ)
    (hFwd : ∀ a : Γ, dist (a • o) o < s →
      ∃ b : Δ, ∀ z : ℍ, E (a • z) = b • E z)
    (hBack : ∀ b : Δ, dist (b • E o) (E o) < s →
      ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z)
    (z : ℍ) (hBudget : 2 * dist z o + 2*normInnerCut < s) :
    groupCapFactor Γ (OrbitSurface.projection Γ z) =
      groupCapFactor Δ (OrbitSurface.projection Δ (E z)) := by
  by_cases hC : groupCapFactor Γ (OrbitSurface.projection Γ z) = 1
  · by_cases hD : groupCapFactor Δ (OrbitSurface.projection Δ (E z)) = 1
    · exact hC.trans hD.symm
    · have hBudget' : 2 * dist (E z) (E o) + 2*normInnerCut < s := by rwa [E.dist_eq]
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
      have h := old_groupCapFactor_eq_of_nontrivial Δ Γ E.symm (E o) s
        hForward' hBackward' (E z) hBudget' hD
      rwa [E.symm_apply_apply,eq_comm] at h
  · exact old_groupCapFactor_eq_of_nontrivial Γ Δ E o s hFwd hBack z hBudget hC

/-- The same physical old-ball isometry identifies both modified tensors on the smaller old ball. -/
theorem old_rooted_ball_recovers_groupModifiedOldFactor {o p : ℍ} {r : ℝ} (hr : 0 < r)
    (F : AmbientBall Γ (OrbitSurface.projection Γ o) r ≃ᵢ
      AmbientBall Δ (OrbitSurface.projection Δ p) r)
    (hF : F (ambientBallRoot Γ (OrbitSurface.projection Γ o) r hr.le) =
      ambientBallRoot Δ (OrbitSurface.projection Δ p) r hr.le) :
    ∃ E : ℍ ≃ᵢ ℍ, E o = p ∧
      (∀ z : ball o r, OrbitSurface.projection Δ (E z.val) =
        quotientBallRead Γ Δ F z) ∧
      ∀ z : ℍ, dist z o + 1/4 ≤ r →
        groupModifiedOldFactor Γ (OrbitSurface.projection Γ z) =
          groupModifiedOldFactor Δ (OrbitSurface.projection Δ (E z)) := by
  obtain ⟨E,hE,hLift,hFwd,hBack⟩ :=
    pointed_ball_recognizes_short_decks_with_lift Γ Δ hr F hF
  have hBack' (b : Δ) (hb : dist (b • E o) (E o) < 2*r) :
      ∃ a : Γ, ∀ z : ℍ, E (a • z) = b • E z := hBack b (by simpa only [hE] using hb)
  refine ⟨E,hE,hLift,fun z hz => ?_⟩
  have hCollar : 2 * dist z o + 1/2 ≤ 2*r := by linarith
  have hCap : 2 * dist z o + 2*normInnerCut < 2*r := by linarith [normInnerCut_le_outer]
  unfold groupModifiedOldFactor
  rw [old_groupCapFactor_eq_of_local_lift Γ Δ E o (2*r) hFwd hBack' z hCap,
    old_groupGlobalFactor_eq_of_local_lift Γ Δ E o (2*r) hFwd hBack' z hCollar]

end WP.V5.Spectral.CuspRelative
